import JPEG2000

/-!
# Parallel tile and component reconstruction (task 8.3b)

Plan.md §4 S6 (determinism), §6 item 6 (parallelism with pure `Task`s). T.800 B.9–B.12,
Annexes F and G.

The compiled decoder runs `Decode.withTilesPar` and `TileDispatch.tilePar` (`@[csimp]`).
`Limits.tier1BatchSize` below four selects fully serial decoding; the default runs four tiles
and four tile-components concurrently. The checks compare both settings on every exact
sample, the saturation count and the error value:

* multi-tile, multi-component and 257-component conformance streams at reductions 0 and 1;
* truncated and byte-corrupted copies of multi-tile streams, so that the first failing
  tile (packet or reconstruction stage) and the cumulative pass budget decide the error;
* a pass budget (`maxCodingPasses`) that runs out in a later tile;
* the generic `Parallel.pipeline` and `Parallel.windowMap` against their serial references
  with failures at every position and widths one to five;
* the adaptive Tier-1 window (task 8.3c): `Parallel.foldWhen` for both decisions against the
  serial fold, the edges of `Parallel.worthSpawning`, and `p1_02.j2k`, whose large bands pass
  the rule (the other small conformance streams decode every band serially).

Corpus-backed cases are skipped when `corpus/files` is absent.
-/

namespace JPEG2000.Tests.ParallelDecode

open JPEG2000

/-- Directory of the conformance codestreams. -/
def corpusDir : System.FilePath := "corpus/files/openjpeg-data/input/conformance"

/-- Equality of two outcomes, including the error value. -/
instance {ε α : Type} [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

/-- Every observable of a decode: geometry, exact samples, saturation, or the error. -/
def observe (r : Except Error CodestreamImage) :
    Except Error (Array (Nat × Nat × Nat × Nat × Array (Option Int)) × Nat) :=
  r.map fun img => (img.comps.map fun c =>
    (c.x0, c.y0, c.width, c.height, Array.ofFn (n := c.width * c.height) fun i => c.get? i),
    img.saturatedBlocks)

/-- Serial limits (Tier-1 and transforms) with an optional pass budget. -/
def serialLimits (L : Limits) : Limits := { L with tier1BatchSize := 1 }

/-- Compare serial and parallel decodes of one input. Returns whether the serial decode
failed, and a failure message when the outcomes differ. -/
def compare (L : Limits) (data : ByteArray) (red : Nat) : Bool × Option String :=
  let s := observe (decodeCodestream (serialLimits L) data red)
  (match s with | .error _ => true | .ok _ => false, Id.run do
  let fails := [L, { L with tier1BatchSize := 5 }].filterMap fun P =>
    let p := observe (decodeCodestream P data red)
    let label := fun (r : Except Error _) => match r with | .ok _ => "ok" | .error e => toString e
    if p == s then none else
      some s!"batch {P.tier1BatchSize}: {label p} vs serial {label s}"
  return fails.head?)

/-- Generic pipeline: a producer failing at `pf` and a consumer failing at `cf`. -/
def pipelineCases : Bool := Id.run do
  let xs := List.range 11
  for pf in List.range 13 do
    for cf in List.range 13 do
      let prod := fun (a : Nat) (x : Nat) =>
        if x = pf then (Except.error s!"p{x}" : Except String (Nat × Nat)) else .ok (x * 3, a + x)
      let cons := fun (b : List Nat) (y : Nat) =>
        if y = 3 * cf then (Except.error s!"c{y}" : Except String (List Nat)) else .ok (y :: b)
      let serial := Parallel.interleave prod cons xs 0 []
      for w in [1, 2, 3, 4, 5] do
        if h : 0 < w then
          let par := Parallel.pipeline w h prod (fun y => Task.spawn fun _ => y)
            (fun b t => cons b t.get) xs 0 []
          if par != serial then return false
          let f := fun x => if x = pf then (Except.error s!"m{x}" : Except String Nat) else .ok (x + cf)
          if Parallel.windowMap w h f xs #[] != (List.toArray <$> xs.mapM f) then return false
  return true

/-- `Parallel.foldWhen` for both decisions and two widths, with a failing preparation or
placement at every position, against the serial array fold. -/
def foldWhenCases : Bool := Id.run do
  let xs := (List.range 37).toArray
  for bad in List.range 39 do
    for par in [true, false] do
      for L in [({} : Limits), { tier1BatchSize := 1 }, { tier1BatchSize := 5 }] do
        let prep := fun (x : Nat) => if x = bad then none else some (x * 7)
        let commit := fun (acc : List Nat) (y : Option Nat) => match y with
          | none => (Except.error (.malformed (Location.at .tier1) s!"prepare {bad}") : Except Error (List Nat))
          | some v => if v = 7 * (bad - 1) ∧ bad % 3 = 0 then .error (.malformed (Location.at .tier1) s!"commit {v}")
            else .ok (v :: acc)
        let serial := xs.foldlM (fun z x => commit z (prep x)) []
        if Parallel.foldWhen par L prep commit xs [] != serial then return false
  return true

open Tier2.Packet in
/-- A record with `passes` passes on a `w`×1 rectangle and one segment of `bytes` bytes. -/
def record (passes w bytes : Nat) : CodeBlock :=
  { geom := { index := 0, gx := 0, gy := 0, rect := { x0 := 0, y0 := 0, x1 := w, y1 := 1 } },
    numPasses := passes,
    segments := #[{ ranges := #[{ offset := 0, length := bytes }], passes := passes }] }

/-- Edges of the adaptive rule: both thresholds, and records Tier-1 skips do not count. -/
def worthCases : Bool :=
  let big := Parallel.spawnMinBytes
  let four (b : Nat) := Array.replicate 4 (record 1 8 b)
  Parallel.worthSpawning (four (big / 4)) &&
  !Parallel.worthSpawning (four (big / 4 - 1)) &&
  !Parallel.worthSpawning (Array.replicate 3 (record 1 8 big)) &&
  -- uncoded (no passes) and empty records add neither count nor bytes
  !Parallel.worthSpawning ((Array.replicate 3 (record 1 8 big)).push (record 0 8 big)) &&
  !Parallel.worthSpawning ((Array.replicate 3 (record 1 8 big)).push (record 3 0 big)) &&
  Parallel.worthSpawning ((Array.replicate 5 (record 0 8 big)) ++ four (big / 4)) &&
  !Parallel.worthSpawning #[]

/-- Runs the suite; returns the number of failures. -/
def run : IO Nat := do
  let mut n := 0
  if !pipelineCases then
    IO.eprintln "  FAIL parallel-decode: generic pipeline or window map differs from serial"
    n := n + 1
  if !foldWhenCases then
    IO.eprintln "  FAIL parallel-decode: Parallel.foldWhen differs from the serial fold"
    n := n + 1
  if !worthCases then
    IO.eprintln "  FAIL parallel-decode: Parallel.worthSpawning thresholds"
    n := n + 1
  if !(← corpusDir.isDir) then
    IO.println "  parallel-decode: corpus/files missing, corpus cases skipped"
    return n
  let mut cases := 0
  let mut errors := 0
  for name in ["p0_03.j2k", "p0_06.j2k", "p0_10.j2k", "p0_13.j2k", "p1_04.j2k", "p1_05.j2k",
      "p1_06.j2k", "p1_07.j2k", "p1_02.j2k"] do
    let data ← IO.FS.readBinFile (corpusDir / name)
    for red in [0, 1] do
      cases := cases + 1
      let (bad, diff) := compare {} data red
      if bad then errors := errors + 1
      if let some msg := diff then
        IO.eprintln s!"  FAIL parallel-decode: {name} r{red}: {msg}"
        n := n + 1
  -- Damaged multi-tile streams: the first failing tile decides the error in both settings.
  for name in ["p0_10.j2k", "p1_06.j2k", "p1_04.j2k", "p1_02.j2k"] do
    let data ← IO.FS.readBinFile (corpusDir / name)
    let mut variants : Array (String × ByteArray) := #[]
    for k in [3, 5, 7, 9] do
      variants := variants.push (s!"truncated {k}/10", data.extract 0 (data.size * k / 10))
    for k in [2, 4, 6, 8] do
      let at_ := data.size * k / 10
      let d := ByteArray.mk (data.data.mapIdx fun i b =>
        if at_ ≤ i ∧ i < at_ + 24 then b ^^^ 0xA5 else b)
      variants := variants.push (s!"corrupted at {k}/10", d)
    for (label, d) in variants do
      cases := cases + 1
      let (bad, diff) := compare {} d 0
      if bad then errors := errors + 1
      if let some msg := diff then
        IO.eprintln s!"  FAIL parallel-decode: {name} {label}: {msg}"
        n := n + 1
  -- A cumulative pass budget that runs out in a later tile.
  let data ← IO.FS.readBinFile (corpusDir / "p1_06.j2k")
  for budget in [50, 400, 2000] do
    cases := cases + 1
    let (bad, diff) := compare { maxCodingPasses := budget } data 0
    if bad then errors := errors + 1
    if let some msg := diff then
      IO.eprintln s!"  FAIL parallel-decode: p1_06.j2k pass budget {budget}: {msg}"
      n := n + 1
  IO.println s!"  parallel-decode: {cases} serial/parallel comparisons, {errors} rejected inputs"
  return n

end JPEG2000.Tests.ParallelDecode
