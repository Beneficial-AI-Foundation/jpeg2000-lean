import JPEG2000.Image
import Spec.Decode
import Fuzz.Mutate
import Lean.Data.Json
import Std.Data.HashMap

/-!
# `fuzz`: mutation fuzzer for `JPEG2000.decode` (tasks 9.1, 9.11)

Plan.md §8.6 (fuzzing), §4 S1–S3 (totality, no out-of-bounds, resource bounds), §3 rule 3
(limits). T.800 Annex A / I for the structure the mutators aim at.

`lake exe fuzz [--iters N] [--seed S] [--start K] [--limits tight|default] [--opj] [--digest]
[--timeout-ms T] [--mem-cap-mb M] [--slow-factor F] [--slow-floor-ms M] [--max-seed-kb K]
[--root DIR] [--manifest FILE] [--findings DIR] [--log FILE] [--fail-on-slow] [--fail-on-diff]
[--replay FILE]`

Seeds are the manifest files with role `conformance-stream`, `jp2` or `benchmark`, and the
`pdf_jpx` list (those no larger than `--max-seed-kb`). Case `i` is a pure function of
`(seed, i)`: a seed input and a donor input are chosen and 1–3 mutations applied (bit flips,
byte set / insert / delete, duplicate / remove / splice of a marker segment or box, rewrites
of `Lxxx` / `Psot` / `Nppm` / `LBox` fields, truncation); `--start K --iters 1` replays it.

## Two processes

The command starts itself again as a **worker** that runs the cases, and waits for it. Pure code
cannot be interrupted, so a thread of the worker watches each call of the decoder and ends the
worker when the call

* uses more than `--timeout-ms` of CPU time (or ten times as much wall time, which catches a
  deadlock without blaming a busy machine), or
* brings the resident memory above `--mem-cap-mb`.

The parent saves the input as `hang-*` or `escape-mem-*`, or as `crash-*` if the worker died for
any other reason, and starts a new worker at the next case. One bad input therefore costs one
timeout, not the campaign.

## What is recorded

* the result class (`ok`, `truncated`, `malformed`, `unsupported`, `limit:<kind>`), of `decode`
  followed by `interleaved8`, which forces every lazily mapped sample;
* **slow** cases: more than `max(slow-factor × the seed's unmutated time, slow-floor-ms)` of both
  wall and CPU time, twice in a row (reported, not a failure);
* **limit escapes**: an accepted image whose size breaks `Limits` (area, output bytes, work
  cells, component count, plane geometry), or peak memory (`VmHWM`, reset before each decode)
  above the cap;
* with `--opj`: for streams we accept, `opj_decompress` on the mutated codestream and a
  per-component comparison with the raw planes of the public `decodeCodestream` (reversible
  components sample by sample, others on the PGX header only). Disagreements are either in a
  known group of `docs/fuzz-findings.md` (see `knownGroup`) or **new**.

Each case adds one tab-separated line to the log (`--log`, default in the findings directory):
index, class, error text or digest of the samples (`--digest`), OpenJPEG verdict and detail, seed
file, mutations, flags, wall µs, CPU ms, peak kB. The first seven fields do not depend on the
machine or on `LEAN_NUM_THREADS`, so two runs are compared with `cut -f1-7`.

Exit status: 0 clean; 1 on a crash, hang, limit escape or new disagreement (also on slow cases with
`--fail-on-slow` and on known disagreements with `--fail-on-diff`); 2 when the harness itself
failed.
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

/-! ## Differential against opj_decompress -/

/-- PGX bytes of `w × h` samples, as OpenJPEG writes them. -/
def pgxOf (signed : Bool) (depth w h : Nat) (get : Nat → Option Int) : ByteArray := Id.run do
  let bps := min (Header.bytesPerSample depth) 4
  let hdr := s!"PG ML {if signed then "-" else "+"} {depth} {w} {h}\n"
  let mut out := ByteArray.emptyWithCapacity (hdr.utf8ByteSize + w * h * bps)
  out := out.append hdr.toUTF8
  for i in [0:w * h] do
    let v : UInt32 := (Int32.ofInt ((get i).getD 0)).toUInt32
    if bps == 4 then out := out.push (v >>> 24).toUInt8 |>.push (v >>> 16).toUInt8
    if bps ≥ 2 then out := out.push (v >>> 8).toUInt8
    out := out.push v.toUInt8
  return out

/-- PGX bytes of a component of the public decoder. -/
def pgx (c : CodestreamComponent) : ByteArray := pgxOf c.signed c.depth c.width c.height c.get?

/-- Index of the first `\n` (the end of the PGX header line). -/
def headerEnd (b : ByteArray) : Nat := Id.run do
  for i in [0:b.size] do
    -- not `b.data`: that copies the whole array
    if b[i]?.getD 0 == 10 then return i + 1
  return b.size

/-- Whether every tile of component `c` uses the reversible 5/3 transform. -/
def reversibleComp (h : Header.Header) (c : Nat) : Bool :=
  let rev := fun (cd : Header.Coding) => ((cd.comps.getD c default).transform == .reversible53)
  rev h.defaults && h.tiles.all (rev ·.coding)

/-! ### Known disagreements

`docs/fuzz-findings.md` explains three ways in which OpenJPEG 2.5.3 departs from us on reversible
components. `emulate` is our own decoder with exactly those changes, each behind a switch. A
disagreement is *known* only when the emulation reproduces **every sample** of OpenJPEG's output,
and the emulation without changes every sample of ours. A stream that merely looks like a known
group (it has an ROI, or a missing tile) but differs in any other way is new. -/

/-- The changes that turn our decoder into OpenJPEG 2.5.3. -/
structure Quirks where
  /-- Group A: the ROI threshold is applied to `2m + 2^l` instead of `m`. -/
  roi : Bool := false
  /-- Group B: tiles without tile-parts are 0 instead of the DC offset. -/
  blank : Bool := false
  /-- Group D: the main COD discards every main COC before it. -/
  cod : Bool := false

/-- Reversible dequantisation as `opj_t1_clbl_decode_processor` does it: OpenJPEG holds
`x = 2m + 2^l` (`l` the last decoded plane), unshifts it when `x ≥ 2^s`, then halves it. -/
def opjRevCoeff (s : Nat) (v : Int32) (l : Nat) : Int32 × Bool :=
  let m := v.toInt.natAbs
  if m == 0 then (0, true) else
  let x := 2 * m + 2 ^ l
  let r : Int := ((if 2 ^ s ≤ x then x / 2 ^ s else x) / 2 : Nat)
  (Int32.ofInt (if v < 0 then -r else r), true)

/-- `Quant.dequantBlock` for a reversible band with `opjRevCoeff`. -/
def opjDequant (dst : Bytes.Plane) (tc : Header.Rect) (nl r : Nat) (b : Tier2.Geometry.Band)
    (cb : Header.Rect) (q : Spec.Quant.BandQuant) (o : Tier1.CodeBlockOut) : Bytes.Plane × Bool :=
  let band := Tier2.Geometry.bandRect tc (Tier2.Geometry.bandLevel nl r) b
  let (ox, oy) := Quant.bandOrigin tc nl r b
  Quant.blockRows (opjRevCoeff q.roiShift) o (ox + (cb.x0 - band.x0)) (oy + (cb.y0 - band.y0))
    o.plane.height 0 dst true

/-- Drops the main COC segments that stand before the main COD. -/
def dropEarlyCoc (h : Header.Header) (cs : ByteArray) : ByteArray := Id.run do
  let ms := h.main.markers
  let cod := ((ms.find? (·.code == 0xFF52)).map (·.pos)).getD 0
  let mut out := cs
  for m in ms.reverse do
    if m.code == 0xFF53 && m.pos < cod then out := cut out m.pos (m.pos + m.len)
  return out

/-- Our decoder with the quirks `k`, reversible components only (others stay 0): the skeleton
`Spec.Decode.codestreamWith` with the stages of the compact decoder. -/
def emulate (k : Quirks) (L : Limits) (h : Header.Header) (cs : ByteArray) :
    Except Error DecodedImage :=
  let cs := if k.cod then dropEarlyCoc h cs else cs
  let zero := Bytes.Plane.zero 0 0
  let recon := fun (tc : Tier2.Geometry.TileCompGeom) d F r precs =>
    if tc.params.transform == .reversible53 then
      Spec.Decode.tileCompWith (Bytes.Plane.zeroChecked L Assemble.loc) (Assemble.decodeBlock cs)
        (fun pl rc nl r b cb q F o =>
          if k.roi && q.roiShift > 0 then pure (opjDequant pl rc nl r b cb q o)
          else Quant.dequantBlock pl rc nl r b cb q F o)
        (fun _ pl rc nl sat => do return (← DWT53.idwt53 pl rc nl, sat)) tc d F r precs
    else do return (← Bytes.Plane.zeroChecked L Assemble.loc tc.rect.width tc.rect.height, 0)
  let tile := fun (h : Header.Header) t (tcb : Option Tier2.Packet.TileCodeBlocks) => do
    let o ← Spec.Decode.tileWith
      (fun t comps sat => ({ tile := t, comps, saturated := sat } : Assemble.TileOut)) recon
      (fun (x : Tier2.Packet.TileCodeBlocks) c => x.comps.getD c #[]) #[] zero
      (fun rev pls => if rev then Assemble.inverseMct true pls else pure pls)
      (fun comp _ F => MCT.DcShift.make comp.signed comp.depth.toNat F)
      (fun dc rev pl => if rev then MCT.dcShiftClampRev dc pl else pl) L h t 0 tcb
    if k.blank && tcb.isNone then
      return { o with comps := o.comps.map fun (r, p) => (r, Bytes.Plane.zero p.width p.height) }
    return o
  Spec.Decode.codestreamWith Tier2.Headers.decodeWithStream (·.passes) tile (·.saturated) id
    JPEG2000.Decode.place
    (fun h info ps sat =>
      { header := h, reduce := 0, comps := info.zipWith (fun m p => { m with plane := p }) ps,
        saturatedBlocks := sat }) L cs 0

/-- The known group (or combination of groups) that explains why `theirs` differs from `ours`
(PGX bytes per component), if any. Only components with `rev` are compared; the caller has
checked the headers of the others. -/
def knownGroup (L : Limits) (h : Header.Header) (cs : ByteArray) (rev : Nat → Bool)
    (ours theirs : Array ByteArray) : Option String :=
  let gives := fun (k : Quirks) (want : Array ByteArray) =>
    match emulate k L h cs with
    | .error _ => false
    | .ok d => d.comps.size == want.size && (List.range want.size).all fun c =>
      !rev c || (let x := d.comps.getD c default
        pgxOf x.signed x.depth x.width x.height (fun i => (x.plane.get? i).map Int32.toInt)
          == want.getD c .empty)
  let isRoi := fun (p : Header.CompParams) =>
    p.transform == .reversible53 && 0 < p.roiShift && p.roiShift < 31
  let a := h.tiles.any (·.coding.comps.any isRoi)
  let b := h.tiles.size < TilePart.numTiles h.siz
  let d := (dropEarlyCoc h cs).size != cs.size
  let tries : List (String × Quirks) :=
    [("A", { roi := true }), ("B", { blank := true }), ("D", { cod := true }),
     ("A+B", { roi := true, blank := true }), ("A+D", { roi := true, cod := true }),
     ("B+D", { blank := true, cod := true }), ("A+B+D", { roi := true, blank := true, cod := true })]
  let tries := tries.filter fun (_, k) => (!k.roi || a) && (!k.blank || b) && (!k.cod || d)
  if tries.isEmpty || !gives {} ours then none
  else (tries.find? fun (_, k) => gives k theirs).map (·.1)

/-- Some reversible tile-component has a level whose rows or columns are one sample at an odd
position: the precondition of group C of `docs/fuzz-findings.md`. Only a hint in the report;
such a case still counts as new. -/
def loneOdd (h : Header.Header) : Bool :=
  h.tiles.any fun t => (List.range t.coding.comps.size).any fun c =>
    let p := t.coding.comps.getD c default
    let r := t.compRects.getD c default
    p.transform == .reversible53 && (List.range p.levels).any fun k =>
      let q := Assemble.reduceRect r k
      (q.width == 1 && q.x0 % 2 == 1) || (q.height == 1 && q.y0 % 2 == 1)

/-- Runs `opj_decompress` on the codestream of `data` and compares with the raw components of
`decodeCodestream`: (kind, detail); kind is `agree`, `skip`, `known`, `NEW`, `opj-reject` or
`opj-crash`. -/
def opjDiff (w : Watch) (what : String → String) (tmp : System.FilePath) (L : Limits) (data : ByteArray) :
    IO (String × String) := do
  let some cs := codestreamOf data | return ("skip", "no codestream")
  let r ← w.guard (what "codestream") cs (IO.lazyPure fun _ => JPEG2000.decodeCodestream L cs)
  let d ← match r with
    | .ok d => pure d
    | .error _ => return ("skip", "we reject the codestream")
  -- opj_decompress up-samples and colour-converts 3-component streams whose chroma is
  -- sub-sampled (its sYCC heuristic), so the raw planes are not comparable.
  if d.comps.size == 3 && ((d.comps.getD 1 default).dx > 1 || (d.comps.getD 1 default).dy > 1) then
    return ("skip", "opj sYCC heuristic")
  let inp := tmp / "in.j2k"
  for e in (← tmp.readDir) do
    if e.fileName.startsWith "out" then IO.FS.removeFile e.path
  IO.FS.writeBinFile inp cs
  let out ← IO.Process.output
    { cmd := "timeout", args := #["-k", "5", "30", "opj_decompress", "-i", inp.toString, "-o",
        (tmp / "out.pgx").toString] }
  if out.exitCode != 0 then
    return if out.exitCode ≥ 124 then ("opj-crash", s!"exit {out.exitCode}")
      else ("opj-reject", s!"exit {out.exitCode}")
  let mut outs := 0
  for e in (← tmp.readDir) do
    if e.fileName.startsWith "out" then outs := outs + 1
  if outs != d.comps.size then
    return ("NEW", s!"component count: ours {d.comps.size}, opj {outs}")
  let ours := d.comps.map pgx
  let mut theirs : Array ByteArray := #[]
  let mut headers : Array String := #[]
  let mut samples : Array String := #[]
  let text := fun (b : ByteArray) =>
    (String.fromUTF8? (b.extract 0 (headerEnd b - 1))).getD "(not text)"
  for k in [0:d.comps.size] do
    let t ← try IO.FS.readBinFile (tmp / s!"out_{k}.pgx") catch _ => pure ByteArray.empty
    theirs := theirs.push t
    let o := ours.getD k .empty
    if o.extract 0 (headerEnd o) != t.extract 0 (headerEnd t) then
      headers := headers.push s!"comp {k} header [ours {text o} | opj {text t}]"
    else if reversibleComp d.header k && o != t then
      samples := samples.push s!"comp {k} samples"
  if headers.isEmpty && samples.isEmpty then return ("agree", "")
  let detail := ", ".intercalate (headers ++ samples).toList
  if !headers.isEmpty then return ("NEW", detail)
  let g ← w.guard (what "emulation") cs (IO.lazyPure fun _ =>
    knownGroup L d.header cs (reversibleComp d.header) ours theirs)
  match g with
  | some g => return ("known", s!"group {g}")
  | none => return ("NEW", detail ++ (if loneOdd d.header then " (lone odd sample: group C?)" else ""))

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

/-- Replays one file. -/
def replay (o : Opts) (f : String) : IO UInt32 := do
  let data ← IO.FS.readBinFile f
  let tmp ← IO.FS.createTempDir
  let w ← Watch.start o (tmp / "inflight").toString
  let L := o.limits
  IO.println s!"{f}: {data.size} bytes, stopped (exit {abortStatus}) after {o.timeout} ms CPU"
  (← IO.getStdout).flush
  let r ← timedDecode w "-\treplay" L data
  IO.println s!"class {r.cls} {r.note}, {ms r.wallNs} ms wall, {r.cpuMs} ms CPU, peak {r.peakKb / 1024} MB, escape {r.escape.getD "none"}"
  let mut bad := r.escape.isSome
  if o.digest && r.cls == "ok" then
    if let .ok img := JPEG2000.decode L data then IO.println s!"digest {digest img}"
  if o.opj then
    let (k, dt) ← opjDiff w (fun p => s!"-\t{p}") tmp L data
    IO.println s!"opj: {k} {dt}"
    bad := bad || k == "NEW"
  IO.FS.removeDirAll tmp
  return if bad then 1 else 0

/-! ## The case log -/

/-- One line of the log; tabs and line breaks inside fields become spaces. -/
def logLine (fields : List String) : String :=
  "\t".intercalate (fields.map fun f =>
    f.map fun c => if c == '\t' || c == '\n' || c == '\r' then ' ' else c) ++ "\n"

/-- The log path. -/
def Opts.logPath (o : Opts) : String :=
  o.log.getD s!"{o.findings}/cases-s{o.seed}-k{o.start}.tsv"

/-- The input of case `i`: seed index, seed name, mutations, bytes. -/
def caseInput (o : Opts) (seeds : Array (String × ByteArray)) (i : Nat) :
    Nat × String × String × ByteArray := Id.run do
  let rng := Rng.ofCase o.seed i
  let ((si, di), rng) := Id.run ((do
    let a ← below seeds.size
    let b ← below seeds.size
    pure (a, b) : R (Nat × Nat)).run rng)
  let (sname, sdata) := seeds.getD si default
  let ((desc, data), _) := Id.run ((mutate sdata (seeds.getD di default).2).run rng)
  return (si, sname, desc, data)

/-! ## The worker -/

/-- Runs cases `start … start + iters − 1` and appends one line per case to the log. -/
def worker (o : Opts) (stem : String) : IO UInt32 := do
  let L := o.limits
  let seeds ← loadSeeds o
  if seeds.isEmpty then
    IO.eprintln "fuzz: no seed files (run scripts/fetch-corpus.py)"; return 2
  let w ← Watch.start o stem
  let mut base : Array Nat := #[]
  for (n, b) in seeds do
    let mut best := 0
    for k in [0:3] do
      let r ← timedDecode w s!"-\tbaseline\t{n}\t" L b
      if k == 0 || r.wallNs < best then best := r.wallNs
    base := base.push best
  let tmp ← IO.FS.createTempDir
  let log ← IO.FS.Handle.mk o.logPath .append
  let mut saved := 0
  let mut minimised := 0
  for i in [o.start:o.start + o.iters] do
    let (si, sname, desc, data) := caseInput o seeds i
    let what := fun (phase : String) => s!"{i}\t{phase}\t{sname}\t{desc}"
    let r ← timedDecode w (what "decode") L data
    let info := s!"case {i} seed {o.seed} from {sname}: {desc}; class {r.cls}; {ms r.wallNs} ms wall, {r.cpuMs} ms CPU"
    let name (k : String) := s!"{k}-s{o.seed}-i{i}"
    let mut flags : Array String := #[]
    -- limit escapes
    let mem := if o.memCapKb > 0 && r.peakKb > o.memCapKb then some s!"peak memory {r.peakKb / 1024} MB"
      else none
    if let some why := r.escape <|> mem then
      flags := flags.push s!"ESCAPE {why}"
      IO.println s!"ESCAPE {info}: {why}"
      saveFinding o.findings (name "escape") data s!"{info}\n{why}"
    -- slow: confirmed by a second run
    let b := base.getD si 0
    let thr := max (o.slowFactor * b) (o.slowFloorMs * 1000000)
    let slow : Bool ← if r.ns > thr then do
        let r' ← timedDecode w (what "confirm") L data
        pure (decide (r'.ns > thr))
      else pure false
    if slow then
      flags := flags.push s!"SLOW {r.ns / max b 1}x"
      IO.println s!"SLOW {info} (seed time {ms b} ms)"
    let mut note := r.note
    if o.digest && r.cls == "ok" then
      let d ← w.guard (what "digest") data (IO.lazyPure fun _ =>
        match JPEG2000.decode L data with
        | .ok img => toString (digest img)
        | .error e => s!"second run: {e}")
      note := (note ++ " " ++ d).trimAscii.toString
    -- differential
    let (k, dt) ← if o.opj && r.cls == "ok" then opjDiff w what tmp L data else pure ("", "")
    log.putStr (logLine [toString i, r.cls, note, k, dt, sname, desc, "; ".intercalate flags.toList,
      toString (r.wallNs / 1000), toString r.cpuMs, toString r.peakKb])
    log.flush
    -- findings, after the log line so that an abort here does not lose the case
    if slow && minimised < 3 then
      minimised := minimised + 1
      let m ← minimize (fun d => return (← timedDecode w (what "minimise") L d).ns > thr) data
        (if r.ns > 1000000000 then 0 else 100)
      saveFinding o.findings (name "slow") data info
      saveFinding o.findings (name "slow-min") m s!"{info}\nminimised {data.size} -> {m.size} bytes"
    if k == "NEW" then
      IO.println s!"NEW DISAGREEMENT {info}: {dt}"
      if saved < 200 then
        saved := saved + 1
        saveFinding o.findings (name "diff") data s!"{info}\n{dt}"
        if minimised < 3 then
          minimised := minimised + 1
          let m ← minimize (fun d => return (← opjDiff w (fun p => what s!"minimise, {p}") tmp L d).1 == "NEW") data 60
          saveFinding o.findings (name "diff-min") m
            s!"{info}\n{dt}\nminimised {data.size} -> {m.size} bytes"
    if k == "opj-crash" && saved < 200 then
      saved := saved + 1
      saveFinding o.findings (name "opj-crash") data s!"{info}\n{dt}"
    (← IO.getStdout).flush
  IO.FS.removeDirAll tmp
  -- the watchdog thread never returns: leave without joining it
  IO.Process.forceExit 0

/-! ## The parent: restarts and the summary -/

/-- Prints the summary of a log; returns whether it holds a failure. -/
def summary (o : Opts) : IO Bool := do
  let mut hist : Std.HashMap String Nat := {}
  let mut opjH : Std.HashMap String Nat := {}
  let mut slowN := 0
  let mut escapes := 0
  let mut aborts := 0
  let mut cases := 0
  let mut wall := 0
  let mut cpu := 0
  let mut peak := 0
  let mut top : Array (Nat × String) := #[]
  let h ← IO.FS.Handle.mk o.logPath .read
  repeat
    let l ← h.getLine
    if l.isEmpty then break
    let f := ((l.dropEndWhile (· == '\n')).toString.splitOn "\t").toArray
    let g := fun k => f.getD k ""
    let isAbort := g 1 == "HANG" || g 1 == "MEMORY" || g 1 == "CRASH"
    if isAbort then aborts := aborts + 1
    -- an abort while minimising follows the line of its case
    if !(isAbort && g 7 == "extra") then
      cases := cases + 1
      hist := hist.insert (g 1) (hist.getD (g 1) 0 + 1)
    if ((g 7).splitOn "ESCAPE").length > 1 then escapes := escapes + 1
    if ((g 7).splitOn "SLOW").length > 1 then slowN := slowN + 1
    if g 3 != "" then
      let key := if g 3 == "agree" then "agree" else s!"{g 3}: {g 4}"
      opjH := opjH.insert key (opjH.getD key 0 + 1)
    let us := (g 8).toNat?.getD 0
    wall := wall + us
    cpu := cpu + (g 9).toNat?.getD 0
    peak := max peak ((g 10).toNat?.getD 0)
    if top.size < 5 || us > (top.back?.getD (0, "")).1 then
      top := (top.push (us, s!"case {g 0} from {g 5}: {g 6}; {g 1}; {g 9} ms CPU, peak {(g 10).toNat?.getD 0 / 1024} MB")).qsort
        (fun a b => a.1 > b.1) |>.extract 0 5
  let total := (← cpuMs).2
  IO.println "== summary =="
  IO.println s!"cases {cases}; decode {wall / 1000} ms wall, {cpu} ms CPU; campaign {total} ms CPU with children, {cases * 10000 / max total 1 / 10}.{cases * 10000 / max total 1 % 10} cases per CPU second"
  IO.println s!"peak RSS of a decode {peak / 1024} MB (cap {o.memCapKb / 1024} MB), timeout {o.timeout} ms CPU"
  for (k, n) in hist.toArray.qsort (fun a b => a.2 > b.2) do IO.println s!"  {k}: {n}"
  IO.println s!"slow (> {o.slowFactor}x seed time, floor {o.slowFloorMs} ms, confirmed): {slowN}"
  IO.println s!"crashes, hangs, memory aborts: {aborts}"
  IO.println s!"limit escapes: {escapes}"
  let count := fun (p : String) => opjH.fold (fun a k n => if k.startsWith p then a + n else a) 0
  if o.opj then
    IO.println s!"opj differential (inputs we accept): new disagreements {count "NEW"}, known {count "known"}"
    for (k, n) in opjH.toArray.qsort (fun a b => a.1 < b.1) do IO.println s!"  {k}: {n}"
  IO.println "slowest (wall):"
  for (us, t) in top do IO.println s!"  {us / 1000} ms: {t}"
  return aborts > 0 || escapes > 0 || count "NEW" > 0 || (o.failSlow && slowN > 0) ||
    (o.failDiff && count "known" > 0)

/-- The campaign: runs workers until every case is done, saves the input of every aborted one. -/
def supervise (o : Opts) (args : List String) (stem : String) : IO UInt32 := do
  IO.FS.createDirAll o.findings
  IO.FS.writeFile o.logPath ""
  let stop := o.start + o.iters
  IO.println s!"fuzz: limits {if o.tight then "tight" else "default"}, seed {o.seed}, cases {o.start}..{stop - 1}{if o.opj then ", opj" else ""}, log {o.logPath}"
  (← IO.getStdout).flush
  let rmIn := fun (ext : String) => do
    try IO.FS.removeFile (stem ++ ext) catch _ => pure ()
  let mut next := o.start
  let mut broken := false
  while next < stop && !broken do
    for e in [".bin", ".txt", ".why"] do rmIn e
    let child ← IO.Process.spawn
      { cmd := (← IO.appPath).toString, stdin := .null,
        args := (args ++ ["--worker", "--log", o.logPath, "--start", toString next, "--iters",
          toString (stop - next)]).toArray,
        env := #[("FUZZ_STEM", some stem)] }
    let rc ← child.wait
    if rc == 0 then
      next := stop
    else
      let what ← try IO.FS.readFile (stem ++ ".txt") catch _ => pure ""
      let why ← try IO.FS.readFile (stem ++ ".why") catch _ => pure s!"CRASH\texit {rc}"
      let (kind, detail) := match why.splitOn "\t" with
        | [a, b] => (a, b)
        | _ => ("CRASH", why)
      match what.splitOn "\t" with
      | idx :: phase :: src =>
        let kindName := if kind == "HANG" then "hang" else if kind == "MEMORY" then "escape-mem"
          else "crash"
        let data ← IO.FS.readBinFile (stem ++ ".bin")
        let nm := s!"{kindName}-s{o.seed}-i{idx}"
        IO.println s!"{kind} case {idx} seed {o.seed} ({phase}) from {": ".intercalate src}: {detail}; saved {nm}.bin"
        saveFinding o.findings nm data s!"case {idx} seed {o.seed} from {": ".intercalate src}\n{kind} in phase {phase}: {detail}"
        let log ← IO.FS.Handle.mk o.logPath .append
        let extra := (phase.splitOn "minimise").length > 1
        log.putStr (logLine [idx, kind, s!"{phase}: {detail}", "", "", src.getD 0 "", src.getD 1 "",
          if extra then "extra" else "", "0", "0", "0"])
        log.flush
        match idx.toNat? with
        | some i => next := i + 1
        | none => IO.eprintln "fuzz: an unmutated seed file aborts the worker"; broken := true
      | _ =>
        -- no decoder call was running: the harness failed, not the decoder
        IO.eprintln s!"fuzz: worker exit {rc} outside the decoder"
        broken := true
  for e in [".bin", ".txt", ".why"] do rmIn e
  let bad ← summary o
  return if bad then 1 else if broken then 2 else 0

end Fuzz

/-- Entry point of `lake exe fuzz`. -/
def main (args : List String) : IO UInt32 := do
  match Fuzz.parseArgs args {} with
  | .error e => IO.eprintln s!"fuzz: {e}"; return 2
  | .ok o =>
    if let some f := o.replay then
      let rc ← Fuzz.replay o f
      (← IO.getStdout).flush
      -- the watchdog thread never returns: leave without joining it
      IO.Process.forceExit rc.toUInt8
    if o.worker then
      let some stem ← IO.getEnv "FUZZ_STEM" | IO.eprintln "fuzz: --worker is internal"; return 2
      let rc ← Fuzz.worker o stem
      IO.Process.forceExit rc.toUInt8
    Fuzz.supervise o args s!"{o.findings}/inflight-s{o.seed}-k{o.start}"
