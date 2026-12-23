import JPEG2000.Image
import Fuzz.Harness
import Fuzz.Lenient
import Fuzz.OpenJPEG
import Std.Data.HashMap

/-!
# `fuzz`: mutation fuzzer for `JPEG2000.decode` and `decodeLenient` (tasks 9.1, 9.11, 9.26)

Plan.md §8.6 (fuzzing), §4 S1–S3 (totality, no out-of-bounds, resource bounds), §3 rule 3
(limits). T.800 Annex A / I for the structure the mutators aim at.

`lake exe fuzz [--iters N] [--seed S] [--start K] [--limits tight|default] [--opj] [--digest]
[--timeout-ms T] [--mem-cap-mb M] [--slow-factor F] [--slow-floor-ms M] [--max-seed-kb K]
[--root DIR] [--manifest FILE] [--findings DIR] [--log FILE] [--fail-on-slow] [--fail-on-diff]
[--replay FILE] [--lenient] [--old-mutations]`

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

`--lenient` fuzzes the lenient decoder instead: `Fuzz/Lenient.lean` lists its checks. Its log has the
strict result class and the repairs in place of the OpenJPEG verdict and detail, and exit status 1 also
means a broken promise of S5. The rest of this page describes the strict mode.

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

/-! ## Differential against opj_decompress -/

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
  | none => return ("NEW", detail)

/-! ## Replay and cases -/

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
  let mut kindH : Std.HashMap String (Nat × Nat) := {}
  let mut broken := 0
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
    if ((g 7).splitOn "S5 ").length > 1 then broken := broken + 1
    if o.lenient then
      if g 3 != "" then
        let key := s!"strict {g 3}, lenient {g 1}"
        opjH := opjH.insert key (opjH.getD key 0 + 1)
      for k in (g 4).splitOn ", " do
        if let [k, n] := k.splitOn " ×" then
          let (a, b) := kindH.getD k (0, 0)
          kindH := kindH.insert k (a + 1, b + n.toNat?.getD 0)
    else if g 3 != "" then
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
  if o.lenient then
    IO.println s!"broken promises of S5: {broken}"
    for (k, n) in opjH.toArray.qsort (fun a b => a.2 > b.2) do IO.println s!"  {k}: {n}"
    IO.println "repairs (accepted cases with it, entries listed):"
    for k in Lenient.kinds do
      let (a, b) := kindH.getD k (0, 0)
      IO.println s!"  {k}: {a}, {b}"
  if o.opj then
    IO.println s!"opj differential (inputs we accept): new disagreements {count "NEW"}, known {count "known"}"
    for (k, n) in opjH.toArray.qsort (fun a b => a.1 < b.1) do IO.println s!"  {k}: {n}"
  IO.println "slowest (wall):"
  for (us, t) in top do IO.println s!"  {us / 1000} ms: {t}"
  return aborts > 0 || escapes > 0 || broken > 0 || count "NEW" > 0 || (o.failSlow && slowN > 0) ||
    (o.failDiff && count "known" > 0)

/-- The campaign: runs workers until every case is done, saves the input of every aborted one. -/
def supervise (o : Opts) (args : List String) (stem : String) : IO UInt32 := do
  IO.FS.createDirAll o.findings
  IO.FS.writeFile o.logPath ""
  let stop := o.start + o.iters
  IO.println s!"fuzz: limits {if o.tight then "tight" else "default"}, seed {o.seed}, cases {o.start}..{stop - 1}{if o.opj then ", opj" else ""}{if o.lenient then ", lenient" else ""}, log {o.logPath}"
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
    if o.lenient && o.opj then
      IO.eprintln "fuzz: --opj compares strict decoding only"; return 2
    if let some f := o.replay then
      let rc ← if o.lenient then Fuzz.Lenient.replay o f else Fuzz.replay o f
      (← IO.getStdout).flush
      -- the watchdog thread never returns: leave without joining it
      IO.Process.forceExit rc.toUInt8
    if o.worker then
      let some stem ← IO.getEnv "FUZZ_STEM" | IO.eprintln "fuzz: --worker is internal"; return 2
      let rc ← if o.lenient then Fuzz.Lenient.worker o stem else Fuzz.worker o stem
      IO.Process.forceExit rc.toUInt8
    Fuzz.supervise o args s!"{o.findings}/inflight-s{o.seed}-k{o.start}"
