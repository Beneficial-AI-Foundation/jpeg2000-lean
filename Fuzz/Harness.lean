import JPEG2000.Image
import Fuzz.Mutate
import Lean.Data.Json

/-!
# The parts of the fuzz harness that both modes use (tasks 9.1, 9.11, 9.26)

Plan.md §8.6 (fuzzing), §4 S3 (resource bounds). Options, the classification of a result, the
limit-escape check of an image, the watchdog, the measurement of one call, the minimiser, the seed
files and the case log. `Fuzz/Main.lean` describes the command.
-/

namespace Fuzz

open JPEG2000

/-- Command-line options. -/
structure Opts where
  /-- Number of cases. -/
  iters : Nat := 1000
  /-- Campaign seed. -/
  seed : Nat := 1
  /-- Index of the first case. -/
  start : Nat := 0
  /-- Tight (`Limits.strict`) or default limits. -/
  tight : Bool := true
  /-- Differential run against `opj_decompress`. -/
  opj : Bool := false
  /-- Slow threshold factor over the seed's unmutated time. -/
  slowFactor : Nat := 10
  /-- Absolute floor of the slow threshold in ms. -/
  slowFloorMs : Nat := 100
  /-- Seed files larger than this are skipped. -/
  maxSeedKb : Nat := 256
  /-- Resident-memory cap in MB (0 = off; default `tightMemMb` / `defaultMemMb`). -/
  memCapMb : Option Nat := none
  /-- CPU time allowed for one call of the decoder in ms (default 10 s tight, 120 s default). -/
  timeoutMs : Option Nat := none
  /-- Corpus root. -/
  root : String := "corpus/files"
  /-- Manifest path. -/
  manifest : String := "corpus/manifest.json"
  /-- Findings directory. -/
  findings : String := "Fuzz/findings"
  /-- Replay a single file instead of fuzzing. -/
  replay : Option String := none
  /-- Case log (default `<findings>/cases-s<seed>-k<start>.tsv`). -/
  log : Option String := none
  /-- Log a digest of every decoded sample. -/
  digest : Bool := false
  /-- This process is the worker (set by the parent). -/
  worker : Bool := false
  /-- Fail on slow cases. -/
  failSlow : Bool := false
  /-- Fail on known disagreements too. -/
  failDiff : Bool := false
  /-- Fuzz the lenient decoder (`Fuzz/Lenient.lean`). -/
  lenient : Bool := false
  /-- In lenient mode: the mutations of the strict mode only, the same inputs case by case. -/
  oldMutations : Bool := false

/-- Default memory cap in MB under `Limits.strict`. -/
def tightMemMb : Nat := 512

/-- Default memory cap in MB under the default limits (about 2 GiB of planes are legal, see
`JPEG2000/Limits.lean`, plus the display channels). -/
def defaultMemMb : Nat := 5120

/-- The memory cap in kB (0 = off). -/
def Opts.memCapKb (o : Opts) : Nat :=
  (o.memCapMb.getD (if o.tight then tightMemMb else defaultMemMb)) * 1024

/-- The CPU-time limit of one call in ms. -/
def Opts.timeout (o : Opts) : Nat := o.timeoutMs.getD (if o.tight then 10000 else 120000)

/-- The limits of the campaign. -/
def Opts.limits (o : Opts) : Limits := if o.tight then Limits.strict else Limits.default

/-- Parses the arguments. -/
def parseArgs : List String → Opts → Except String Opts
  | [], o => .ok o
  | "--iters" :: v :: r, o => match v.toNat? with
    | some n => parseArgs r { o with iters := n } | none => .error s!"bad --iters {v}"
  | "--seed" :: v :: r, o => match v.toNat? with
    | some n => parseArgs r { o with seed := n } | none => .error s!"bad --seed {v}"
  | "--start" :: v :: r, o => match v.toNat? with
    | some n => parseArgs r { o with start := n } | none => .error s!"bad --start {v}"
  | "--slow-factor" :: v :: r, o => match v.toNat? with
    | some n => parseArgs r { o with slowFactor := n } | none => .error s!"bad --slow-factor {v}"
  | "--slow-floor-ms" :: v :: r, o => match v.toNat? with
    | some n => parseArgs r { o with slowFloorMs := n } | none => .error s!"bad --slow-floor-ms"
  | "--max-seed-kb" :: v :: r, o => match v.toNat? with
    | some n => parseArgs r { o with maxSeedKb := n } | none => .error s!"bad --max-seed-kb"
  | "--mem-cap-mb" :: v :: r, o => match v.toNat? with
    | some n => parseArgs r { o with memCapMb := some n } | none => .error s!"bad --mem-cap-mb"
  | "--timeout-ms" :: v :: r, o => match v.toNat? with
    | some n => parseArgs r { o with timeoutMs := some n } | none => .error s!"bad --timeout-ms"
  | "--limits" :: v :: r, o =>
    if v == "tight" then parseArgs r { o with tight := true }
    else if v == "default" then parseArgs r { o with tight := false }
    else .error s!"bad --limits {v}"
  | "--root" :: v :: r, o => parseArgs r { o with root := v }
  | "--manifest" :: v :: r, o => parseArgs r { o with manifest := v }
  | "--findings" :: v :: r, o => parseArgs r { o with findings := v }
  | "--replay" :: v :: r, o => parseArgs r { o with replay := some v }
  | "--opj" :: r, o => parseArgs r { o with opj := true }
  | "--log" :: v :: r, o => parseArgs r { o with log := some v }
  | "--digest" :: r, o => parseArgs r { o with digest := true }
  | "--worker" :: r, o => parseArgs r { o with worker := true }
  | "--lenient" :: r, o => parseArgs r { o with lenient := true }
  | "--old-mutations" :: r, o => parseArgs r { o with oldMutations := true }
  | "--fail-on-slow" :: r, o => parseArgs r { o with failSlow := true }
  | "--fail-on-diff" :: r, o => parseArgs r { o with failDiff := true }
  | a :: _, _ => .error s!"unknown argument {a}"

/-! ## Classification and the limit-escape check -/

/-- Result class of an error (by constructor, never by text). -/
def errClass : Error → String
  | .truncated .. => "truncated"
  | .malformed .. => "malformed"
  | .unsupported .. => "unsupported"
  | .limitExceeded _ k _ _ => s!"limit:{k}"

/-- Checks an accepted image against `L`: the sizes `decode` promises (Plan.md §4 S3). -/
def escapeCheck (L : Limits) (img : Image) : Option String := Id.run do
  let w := img.width
  let h := img.height
  if w * h > L.maxImageArea then return some s!"image area {w * h} > {L.maxImageArea}"
  let chans := img.channels ++ img.alpha.toArray ++ img.other
  if chans.size > L.maxComponents then return some s!"{chans.size} channels"
  let mut bytes := 0
  for c in chans do
    if c.plane.width != w || c.plane.height != h then return some "channel plane geometry"
    bytes := bytes + w * h * Header.bytesPerSample c.depth
  if bytes > L.maxDecodedBytes then
    return some s!"channel bytes {bytes} > maxDecodedBytes {L.maxDecodedBytes}"
  let mut rbytes := 0
  let mut cells := 0
  for c in img.decoded.comps do
    if c.samples.width != c.width || c.samples.height != c.height then
      return some "component plane geometry"
    rbytes := rbytes + c.width * c.height * Header.bytesPerSample c.depth
    cells := cells + c.width * c.height
  if rbytes > L.maxDecodedBytes then
    return some s!"component bytes {rbytes} > maxDecodedBytes {L.maxDecodedBytes}"
  if cells > L.maxWorkSamples then
    return some s!"component cells {cells} > maxWorkSamples {L.maxWorkSamples}"
  return none

/-- A digest of the geometry and of every exact sample of an image (display channels and raw
components). -/
def digest (img : Image) : UInt64 := Id.run do
  let mut d := mixHash (hash (img.width, img.height, img.x0, img.y0)) (hash img.channels.size)
  for c in img.channels ++ img.alpha.toArray ++ img.other do
    d := mixHash d (hash (c.depth, c.signed))
    for i in [0:img.width * img.height] do d := mixHash d (hash (c.get? i))
  for c in img.decoded.comps do
    d := mixHash d (hash (c.x0, c.y0, c.width, c.height, c.depth, c.signed))
    for i in [0:c.width * c.height] do d := mixHash d (hash (c.get? i))
  return d

/-- Result class, note (error text) and escape of one decode; forces the whole result and the
8-bit display buffer. -/
def classify (L : Limits) (r : Except Error Image) : String × String × Option String :=
  match r with
  | .error e => (errClass e, toString e, none)
  | .ok img =>
    match escapeCheck L img with
    | some w => ("ok", "", some w)
    | none =>
      match img.interleaved8 L with
      | .error e => ("ok", s!"interleaved8: {e}", none)
      | .ok b =>
        if b.size > L.maxDecodedBytes then ("ok", "", some s!"interleaved buffer {b.size} bytes")
        else if b.size != img.width * img.height * img.channels.size then
          ("ok", "", some s!"interleaved buffer {b.size} bytes, not the image size")
        else ("ok", "", none)

/-! ## Process accounting and the watchdog -/

/-- Parent process, resident memory and peak resident memory of this process (kB). -/
def procStatus : IO (Nat × Nat × Nat) := do
  let field (ls : List String) (k : String) : Nat :=
    match ls.find? (·.startsWith k) with
    | some l => (String.ofList (l.toList.filter Char.isDigit)).toNat?.getD 0
    | none => 0
  try
    let ls := (← IO.FS.readFile "/proc/self/status").splitOn "\n"
    return (field ls "PPid:", field ls "VmRSS:", field ls "VmHWM:")
  catch _ => return (0, 0, 0)

/-- CPU time in ms (all threads, 10 ms steps): of this process, and of its finished children. -/
def cpuMs : IO (Nat × Nat) := do
  try
    let l ← IO.FS.readFile "/proc/self/stat"
    -- the fields after the parenthesised command name start with field 3
    let fs := (((l.splitOn ")").getLast?.getD "").splitOn " ").filter (· != "") |>.toArray
    let g := fun k => ((fs.getD (k - 3) "").toNat?.getD 0) * 10
    return (g 14 + g 15, g 16 + g 17)
  catch _ => return (0, 0)

/-- Resets `VmHWM` to the current resident memory (ignored where `/proc` refuses). -/
def resetPeak : IO Unit := do
  try IO.FS.writeFile "/proc/self/clear_refs" "5" catch _ => pure ()

/-- Exit status of a worker ended by its watchdog. -/
def abortStatus : UInt32 := 75

/-- The watchdog's view of the worker. -/
structure Watch where
  /-- Start (wall ns, CPU ms) of the call being watched, if any. -/
  since : IO.Ref (Option (Nat × Nat))
  /-- CPU-time limit in ms. -/
  timeoutMs : Nat
  /-- Memory cap in kB (0 = off). -/
  capKb : Nat
  /-- Path prefix of the files that describe the call being watched: `.bin` the input, `.txt`
  the case and phase, `.why` the reason for an abort. -/
  stem : String

/-- The watchdog thread: ends the process when the watched call exceeds a limit, or when the
parent process is gone. -/
partial def Watch.loop (w : Watch) (parent : Nat) : IO Unit := do
  IO.sleep 20
  let (pp, rss, _) ← procStatus
  if pp != parent then IO.Process.forceExit 2
  if let some (t0, c0) ← w.since.get then
    let wall := ((← IO.monoNanosNow) - t0) / 1000000
    let cpu := (← cpuMs).1 - c0
    let why := if w.capKb > 0 && rss > w.capKb then some s!"MEMORY\tresident {rss / 1024} MB"
      else if cpu > w.timeoutMs || wall > 10 * w.timeoutMs then
        some s!"HANG\t{cpu} ms CPU, {wall} ms wall"
      else none
    if let some y := why then
      -- the call may have ended since `since` was read
      if (← w.since.get).any (·.1 == t0) then
        IO.FS.writeFile (w.stem ++ ".why") y
        IO.Process.forceExit abortStatus.toUInt8
  w.loop parent

/-- Creates the watch and starts its thread. -/
def Watch.start (o : Opts) (stem : String) : IO Watch := do
  let w : Watch := { since := ← IO.mkRef none, timeoutMs := o.timeout, capKb := o.memCapKb, stem }
  let (pp, _, _) ← procStatus
  let _ ← IO.asTask (prio := .dedicated) (w.loop pp)
  return w

/-- Runs one call of the decoder on `data` under the watchdog. `what` is the case index (or
`-`) and the phase, then optionally the seed file and the mutations, separated by tabs. -/
def Watch.guard {α : Type} (w : Watch) (what : String) (data : ByteArray) (act : IO α) : IO α := do
  IO.FS.writeBinFile (w.stem ++ ".bin") data
  IO.FS.writeFile (w.stem ++ ".txt") what
  w.since.set (some (← IO.monoNanosNow, (← cpuMs).1))
  let r ← act
  w.since.set none
  IO.FS.removeFile (w.stem ++ ".txt")
  return r

/-- One measured decode. -/
structure Outcome where
  /-- Wall time in ns. -/
  wallNs : Nat
  /-- CPU time of all threads in ms (10 ms steps). -/
  cpuMs : Nat
  /-- Peak resident memory in kB. -/
  peakKb : Nat
  /-- Result class. -/
  cls : String
  /-- Error text. -/
  note : String
  /-- Broken promise of `Limits`, if any. -/
  escape : Option String

/-- Time that counts as slow: the smaller of wall and CPU time, in ns. Neither a busy machine nor
several threads can raise it. -/
def Outcome.ns (r : Outcome) : Nat :=
  -- below the resolution of the CPU clock only the wall time is known
  if r.wallNs < 50000000 then r.wallNs else min r.wallNs (r.cpuMs * 1000000)

/-- Decodes under the watchdog and measures. -/
def timedDecode (w : Watch) (what : String) (L : Limits) (data : ByteArray) : IO Outcome :=
  w.guard what data do
    resetPeak
    let c0 := (← cpuMs).1
    let t0 ← IO.monoNanosNow
    let r ← IO.lazyPure fun _ => JPEG2000.decode L data
    let (cls, note, escape) ← IO.lazyPure fun _ => classify L r
    let t1 ← IO.monoNanosNow
    let c1 := (← cpuMs).1
    return { wallNs := t1 - t0, cpuMs := c1 - c0, peakKb := (← procStatus).2.2, cls, note, escape }

/-! ## Minimisation -/

/-- Chunk-deletion minimiser: removes ranges while `pred` still holds (at most `budget`
predicate calls). -/
def minimize (pred : ByteArray → IO Bool) (d : ByteArray) (budget : Nat) : IO ByteArray := do
  let mut cur := d
  let mut left := budget
  let mut chunk := cur.size / 2
  while chunk > 0 && left > 0 do
    let mut i := 0
    while i < cur.size && left > 0 do
      let cand := cut cur i (min cur.size (i + chunk))
      left := left - 1
      if ← pred cand then cur := cand else i := i + chunk
    chunk := chunk / 2
  return cur

/-! ## Seeds -/

/-- Seed corpus: (name, bytes) from the manifest. -/
def loadSeeds (o : Opts) : IO (Array (String × ByteArray)) := do
  let txt ← IO.FS.readFile o.manifest
  let j ← match Lean.Json.parse txt with
    | .ok j => pure j
    | .error e => throw (IO.userError s!"manifest: {e}")
  let mut paths : Array String := #[]
  let files := (j.getObjVal? "files" >>= Lean.Json.getArr?).toOption.getD #[]
  for f in files do
    let roles := (f.getObjValAs? (Array String) "roles").toOption.getD #[]
    if roles.any (fun r => r == "conformance-stream" || r == "jp2" || r == "benchmark") then
      match f.getObjValAs? String "path" with
      | .ok p => paths := paths.push p
      | .error _ => pure ()
  let pdf := (j.getObjVal? "pdf_jpx" >>= Lean.Json.getArr?).toOption.getD #[]
  for f in pdf do
    match f.getObjValAs? String "path" with
    | .ok p => if !paths.contains p then paths := paths.push p
    | .error _ => pure ()
  let mut seeds := #[]
  for p in paths do
    let fp : System.FilePath := o.root
    let fp := fp / p
    if !(← fp.pathExists) then continue
    let b ← IO.FS.readBinFile fp
    if b.size > o.maxSeedKb * 1024 then continue
    seeds := seeds.push (p, b)
  return seeds

/-- Writes a finding (`.bin` and `.txt`). -/
def saveFinding (dir : String) (name : String) (data : ByteArray) (info : String) : IO Unit := do
  IO.FS.writeBinFile s!"{dir}/{name}.bin" data
  IO.FS.writeFile s!"{dir}/{name}.txt" (info ++ "\n")

/-- Millisecond rendering of nanoseconds. -/
def ms (ns : Nat) : String := s!"{ns / 1000000}.{(ns / 100000) % 10}"

/-! ## The case log -/

/-- One line of the log; tabs and line breaks inside fields become spaces. -/
def logLine (fields : List String) : String :=
  "\t".intercalate (fields.map fun f =>
    f.map fun c => if c == '\t' || c == '\n' || c == '\r' then ' ' else c) ++ "\n"

/-- The log path. -/
def Opts.logPath (o : Opts) : String :=
  o.log.getD s!"{o.findings}/cases-s{o.seed}-k{o.start}.tsv"

end Fuzz
