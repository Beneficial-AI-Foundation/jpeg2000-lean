import Fuzz.Harness
import Fuzz.LenientCheck
import Fuzz.MutateLenient

/-!
# The lenient mode of the fuzzer (task 9.26)

Plan.md §8.6 (fuzzing), §4 S3 and S5. `fuzz --lenient` runs each case through `decodeCodestream` and
`decodeCodestreamLenient`, and a JP2 file also through `decode` and `decodeLenient`. Each call runs
under the watchdog of `Fuzz/Harness.lean`. The checks:

* the limits, with counts that do not come from the decoder (`Fuzz/LenientCheck.lean`), and the peak
  memory of each call;
* S5, on digests of every sample;
* CPU time: lenient decoding takes more than `--slow-factor` times the reference. That is
  the strict time if strict decoding accepts. If it fails, it may have stopped early, so the reference is
  then the largest of its time, the strict time of the unmutated seed file, and the strict time of a
  sound stream with the same main header (`soundTwin`, or the one that `synthetic` returns).

A quarter of the mutations are those of the strict mode, the others come from
`Fuzz/MutateLenient.lean`; one case in 25 is a synthetic stream. `--old-mutations` generates the cases of
the strict mode instead.
-/

namespace Fuzz.Lenient

open JPEG2000

/-- The input of case `i` in this mode: what to compare its time with (a seed index, or the sound
stream that belongs to a synthetic one), seed name, mutations, bytes. -/
def caseInput (o : Opts) (seeds : Array (String × ByteArray)) (i : Nat) :
    (Nat ⊕ ByteArray) × String × String × ByteArray := Id.run do
  let make : R ((Nat ⊕ ByteArray) × String × String × ByteArray) := do
    let si ← below seeds.size
    let di ← below seeds.size
    let (name, data) := seeds.getD si default
    let donor := (seeds.getD di default).2
    if o.oldMutations then
      let (desc, data) ← mutate data donor
      return (.inl si, name, desc, data)
    if ← chance 1 25 then
      let (desc, data, sound) ← synthetic o.tight
      return (.inr sound, "(synthetic)", desc, data)
    let (desc, data) ← mutateLenient data donor
    return (.inl si, name, desc, data)
  return (make.run (Rng.ofCase o.seed i)).1

/-- A digest of the geometry and of every sample of the component planes. -/
def digestPlanes (img : CodestreamImage) : UInt64 := Id.run do
  let mut d := hash img.comps.size
  for c in img.comps do
    d := mixHash d (hash (c.x0, c.y0, c.width, c.height, c.depth, c.signed))
    for i in [0:c.width * c.height] do d := mixHash d (hash (c.get? i))
  return d

/-- `digest` with the colour space, the ICC profile and the kind of opacity. -/
def digestDisplay (img : Image) : UInt64 :=
  mixHash (digest img) (hash (toString (repr img.space), img.premultiplied, img.iccProfile))

/-- Time and peak memory of one call. -/
structure Cost where
  /-- Wall time in ns. -/
  wallNs : Nat := 0
  /-- CPU time in ms. -/
  cpuMs : Nat := 0
  /-- Peak resident memory in kB. -/
  peakKb : Nat := 0

/-- As `Outcome.ns`. -/
def Cost.ns (c : Cost) : Nat :=
  if c.wallNs < 50000000 then c.wallNs else min c.wallNs (c.cpuMs * 1000000)

/-- Runs one call under the watchdog and measures it. -/
def measured {α : Type} (w : Watch) (what : String) (data : ByteArray) (f : Unit → α) :
    IO (α × Cost) :=
  w.guard what data do
    resetPeak
    let c0 := (← cpuMs).1
    let t0 ← IO.monoNanosNow
    let r ← IO.lazyPure f
    let t1 ← IO.monoNanosNow
    let c1 := (← cpuMs).1
    return (r, { wallNs := t1 - t0, cpuMs := c1 - c0, peakKb := (← procStatus).2.2 })

/-- The result of one case. -/
structure Verdict where
  /-- Result class of `decodeCodestreamLenient`. -/
  cls : String
  /-- Its error text, or the digest of its samples. -/
  note : String
  /-- Result class of `decodeCodestream`. -/
  strict : String
  /-- Repairs, with their numbers. -/
  kinds : String
  /-- Failures: broken limits and S5. -/
  failures : Array String
  /-- Pairs of times in ns (reference, lenient): codestream, and display for a JP2 file. The
  reference is not yet compared with the seed file: `true` if strict decoding fails. -/
  times : Array (Nat × Nat × Bool)
  /-- Cost of `decodeCodestreamLenient`. -/
  cost : Cost
  /-- Largest peak memory of the calls in kB. -/
  peakKb : Nat

/-- The failure without its numbers, to compare failures while minimising. -/
def tag (f : String) : String := f.map fun c => if c.isDigit then '#' else c

/-- Whether the input is a raw codestream. -/
def isRaw (d : ByteArray) : Bool := byteAt d 0 == 0xFF && byteAt d 1 == 0x4F

/-- Runs all four decoders on one input and checks the results. `what` gives the text for the watchdog
from the phase. -/
def examine (o : Opts) (w : Watch) (what : String → String) (data : ByteArray) : IO Verdict := do
  let L := o.limits
  let clsOf := fun {α : Type} (r : Except Error α) => match r with
    | .ok _ => "ok" | .error e => errClass e
  let mut failures : Array String := #[]
  let mut peak := 0
  let mut times := #[]
  -- the planes, each dropped before the next call
  let (rs, cs) ← measured w (what "strict") data fun _ => decodeCodestream L data
  let ds ← w.guard (what "strict digest") data (IO.lazyPure fun _ => rs.map digestPlanes)
  let (rl, cl) ← measured w (what "lenient") data fun _ => decodeCodestreamLenient L data
  let dl ← w.guard (what "lenient digest") data (IO.lazyPure fun _ =>
    rl.map fun r => (digestPlanes r.image, r.damage.clean))
  times := times.push (cs.ns, cl.ns, !rs.isOk)
  peak := max cs.peakKb cl.peakKb
  if let some why := s5 ds dl then failures := failures.push s!"S5 {why}"
  let kinds := match rl with
    | .ok r => ", ".intercalate ((kindCounts r.damage).map fun (k, n) => s!"{k} ×{n}")
    | .error _ => ""
  if let .ok r := rl then
    let esc ← w.guard (what "limits check") data (IO.lazyPure fun _ =>
      headerEscape L data r.image.header <|> planeEscape L r.image)
    let esc ← if esc.isSome then pure esc else
      w.guard (what "passes check") data (IO.lazyPure fun _ => passEscape L r.image.header data)
    if let some why := esc then failures := failures.push s!"ESCAPE {why}"
  let note := match rl, dl with
    | .error e, _ => toString e
    | _, .ok (d, _) => if o.digest then toString d else ""
    | _, _ => ""
  let cls := clsOf rl
  if !isRaw data then
    let shown := fun (r : Except Error Image) => (classify L r).2.2
    let ((rs, _), cs) ← measured w (what "strict display") data fun _ =>
      let r := decode L data; (r, shown r)
    let ds ← w.guard (what "strict display digest") data (IO.lazyPure fun _ => rs.map digestDisplay)
    let ((rl, esc), cl) ← measured w (what "lenient display") data fun _ =>
      let r := decodeLenient L data; (r, shown (r.map (·.image)))
    let dl ← w.guard (what "lenient display digest") data (IO.lazyPure fun _ =>
      rl.map fun r => (digestDisplay r.image, r.damage.clean))
    times := times.push (cs.ns, cl.ns, !rs.isOk)
    peak := max peak (max cs.peakKb cl.peakKb)
    if let some why := s5 ds dl then failures := failures.push s!"S5 display: {why}"
    if let some why := esc then failures := failures.push s!"ESCAPE display: {why}"
  if o.memCapKb > 0 && peak > o.memCapKb then
    failures := failures.push s!"ESCAPE peak memory {peak / 1024} MB"
  return { cls, note, strict := clsOf rs, kinds, failures, times, cost := cl, peakKb := peak }

/-- How many times slower than the reference the lenient decoder was, if that is over the threshold.
`base` is the strict time of the seed file in ns. -/
def slowness (o : Opts) (base : Nat) (v : Verdict) : Option Nat :=
  v.times.foldl (fun a (s, l, failed) =>
    let ref := if failed then max s base else s
    if l > max (o.slowFactor * ref) (o.slowFloorMs * 1000000) then
      some (max (a.getD 0) (l / max ref 1)) else a) none

/-- The time of strict decoding of a sound stream in ns. -/
def referenceNs (L : Limits) (w : Watch) (what : String) (sound : ByteArray) : IO Nat := do
  let (_, c) ← measured w what sound fun _ => decodeCodestream L sound
  return c.ns

/-- Replays one file. -/
def replay (o : Opts) (f : String) : IO UInt32 := do
  let data ← IO.FS.readBinFile f
  let tmp ← IO.FS.createTempDir
  let w ← Watch.start o (tmp / "inflight").toString
  IO.println s!"{f}: {data.size} bytes, stopped (exit {abortStatus}) after {o.timeout} ms CPU"
  (← IO.getStdout).flush
  let v ← examine o w (s!"-\t{·}") data
  IO.println s!"strict {v.strict}, lenient {v.cls} {v.note}, repairs [{v.kinds}]"
  for (s, l, _) in v.times do IO.println s!"strict {ms s} ms, lenient {ms l} ms"
  let b ← referenceNs o.limits w "-\treference" (soundTwin data)
  IO.println s!"strict decoding of the main header with empty packets {ms b} ms; slow: {(slowness o b v).isSome}"
  IO.println s!"peak {v.peakKb / 1024} MB"
  for x in v.failures do IO.println x
  if v.failures.isEmpty then IO.println "no failure"
  IO.FS.removeDirAll tmp
  return if v.failures.isEmpty then 0 else 1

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
  let log ← IO.FS.Handle.mk o.logPath .append
  let mut minimised := 0
  for i in [o.start:o.start + o.iters] do
    let (si, sname, desc, data) := caseInput o seeds i
    let what := fun (phase : String) => s!"{i}\t{phase}\t{sname}\t{desc}"
    let v ← examine o w what data
    let info := s!"case {i} seed {o.seed} from {sname}: {desc}; strict {v.strict}, lenient {v.cls}; {ms v.cost.wallNs} ms wall, {v.cost.cpuMs} ms CPU"
    let name (k : String) := s!"{k}-s{o.seed}-i{i}"
    let mut flags := v.failures
    let b ← do
      let b := match si with | .inl k => base.getD k 0 | .inr _ => 0
      -- the time of a sound stream is measured only when it matters
      if (slowness o b v).isNone then pure b else
        let sound := match si with | .inl _ => soundTwin data | .inr s => s
        pure (max b (← referenceNs L w (what "reference") sound))
    let slow ← match slowness o b v with
      | none => pure none
      | some _ => do
        let v ← examine o w (fun p => what s!"confirm, {p}") data
        pure (slowness o b v)
    if let some x := slow then
      flags := flags.push s!"SLOW {x}x"
      IO.println s!"SLOW {x}x {info} (reference {ms b} ms)"
    log.putStr (logLine [toString i, v.cls, v.note, v.strict, v.kinds, sname, desc,
      "; ".intercalate flags.toList, toString (v.cost.wallNs / 1000), toString v.cost.cpuMs,
      toString v.peakKb])
    log.flush
    let again := fun (d : ByteArray) => examine o w (fun p => what s!"minimise, {p}") d
    -- findings, after the log line so that an abort here does not lose the case
    if !v.failures.isEmpty then
      let whys := "\n".intercalate v.failures.toList
      IO.println s!"FAILURE {info}: {whys}"
      let k := if v.failures.any (·.startsWith "ESCAPE") then "escape" else "s5"
      saveFinding o.findings (name k) data s!"{info}\n{whys}"
      if minimised < 5 then
        minimised := minimised + 1
        let t := tag (v.failures.getD 0 "")
        let m ← minimize (fun d => do
            let v ← again d
            pure (v.failures.any (tag · == t))) data (if v.cost.ns > 1000000000 then 20 else 300)
        saveFinding o.findings (name s!"{k}-min") m
          s!"{info}\n{whys}\nminimised {data.size} -> {m.size} bytes"
    else if slow.isSome then
      saveFinding o.findings (name "slow") data info
      if minimised < 5 then
        minimised := minimised + 1
        let m ← minimize (fun d => do
            let v ← again d
            pure (slowness o b v).isSome) data (if v.cost.ns > 1000000000 then 0 else 100)
        saveFinding o.findings (name "slow-min") m s!"{info}\nminimised {data.size} -> {m.size} bytes"
    (← IO.getStdout).flush
  -- the watchdog thread never returns: leave without joining it
  IO.Process.forceExit 0

end Fuzz.Lenient
