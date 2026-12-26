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
  the rule (the other small conformance streams decode every band serially);
* the sliding windows (task 8.3d): `Parallel.slide` for several window sizes and groupings with
  a failure at every position, its read-ahead bound, `WideAssembly.visitSlide` on a synthetic
  packet store whose failing records lie inside a window and across band borders, the tile
  window, the first item on the caller, and streams with many small blocks or eight tiles.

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
          if Parallel.pipelineSlide w h prod (fun y => Task.spawn fun _ => y)
            (fun b t => cons b t.get) xs 0 [] != serial then return false
          if Parallel.windowMapCaller w h f xs #[] != (List.toArray <$> xs.mapM f) then return false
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

/-- `Parallel.slide` against the serial fold: windows of one to sixteen records, three
groupings (the last never fits a small window) and a failing commit at every position. The
records read from the empty queue on stay within `slideReads_le`. -/
def slideCases : Bool := Id.run do
  let xs := List.range 41
  let weight := fun (x : Nat) => 100 * (x % 7)
  for bad in List.range 43 do
    let f := fun (x : Nat) => x * 3
    let g := fun (acc : List Nat) (y : Nat) =>
      if y = 3 * bad then (Except.error s!"r{y}" : Except String (List Nat)) else .ok (y :: acc)
    let serial := xs.foldlM (fun s x => g s (f x)) []
    for w in [1, 2, 5, 16] do
      for (grain, most) in [(1, 1), (300, 4), (100000, 8)] do
        if Parallel.slide w weight grain most f g xs [] [] != serial then return false
        if Parallel.slideReads w weight grain most f g xs [] [] >
            Parallel.commits g (xs.map f) [] + (w - 1) then return false
        if Parallel.slidePeak (fun _ => 1) w weight grain most f g xs [] [] > w then return false
  return true

open Tier2.Packet in
/-- A packet store of three resolutions with one precinct each, three bands per precinct and
nine records per band; every fourth record has no coding pass. -/
def store (bytes : Nat) : Array (Array PrecinctOut) :=
  (Array.range 3).map fun r => #[{ index := 0, bands := #[.HL, .LH, .HH].mapIdx fun k b =>
    { band := b, rect := { x0 := 0, y0 := 0, x1 := 8, y1 := 1 }, maxZero := 8,
      blocks := (Array.range 9).map fun i =>
        let cb := record (if i % 4 = 3 then 0 else 1) 8 (bytes + i)
        { cb with geom := { cb.geom with index := 100 * r + 10 * k + i } } } }]

/-- `WideAssembly.visitSlide` against the nested serial walk, with a decoding or placement
error at every record: inside a window, at band and resolution borders, and at the end. -/
def visitCases : Bool := Id.run do
  for bytes in [0, 300, 3000] do
    let ps := store bytes
    let all := WideAssembly.records 2 ps
    if all.length != 63 then return false
    if Parallel.worthSliding {} all.length
        (all.foldl (fun n x => n + Parallel.codedBytes x.2.2) 0) != (bytes ≥ 300) then return false
    for bad in 1000 :: all.map (·.2.2.geom.index) do
      for inPlace in [true, false] do
        let fail := fun (i : Nat) => (Except.error (.malformed (Location.at .tier1) s!"block {i}")
          : Except Error (List Nat))
        let decode := fun (r : Nat) (_ : Tier2.Geometry.Band) (cb : Tier2.Packet.CodeBlock) =>
          if !inPlace && cb.geom.index ≥ bad then fail cb.geom.index else .ok [r, cb.geom.index]
        let place := fun (acc : List Nat) (_ : Nat) (_ : Tier2.Geometry.Band)
            (cb : Tier2.Packet.CodeBlock) (o : List Nat) =>
          if inPlace && cb.geom.index ≥ bad then fail cb.geom.index else .ok (o ++ acc)
        let serial := WideAssembly.visitBlocks 2 ps [] fun acc r b cb =>
          decode r b cb >>= place acc r b cb
        for L in [({} : Limits), { tier1BatchSize := 5 }, { tier1BatchSize := 1 }] do
          if WideAssembly.visitSlide L 2 ps [] decode place != serial then return false
  return true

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
  if !slideCases then
    IO.eprintln "  FAIL parallel-decode: Parallel.slide differs from the serial fold or exceeds its window"
    n := n + 1
  if !visitCases then
    IO.eprintln "  FAIL parallel-decode: WideAssembly.visitSlide differs from the serial walk"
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
  -- One tile with several hundred small blocks, eight tiles of three components, and one
  -- component with a window over all bands, whole and damaged.
  for (name, red) in [("_00042.j2k", 2), ("movie_00000.j2k", 2), ("issue559-eci-090-CIELab.jp2", 0),
      ("cthead1.j2k", 0)] do
    let path := corpusDir / ".." / "nonregression" / name
    if ← path.pathExists then
      let data ← IO.FS.readBinFile path
      let at_ := data.size / 2
      let hit := ByteArray.mk (data.data.mapIdx fun i b =>
        if at_ ≤ i ∧ i < at_ + 24 then b ^^^ 0xA5 else b)
      for (label, d) in [("whole", data), ("truncated", data.extract 0 (data.size * 6 / 10)),
          ("corrupted", hit)] do
        cases := cases + 1
        let (bad, diff) := compare {} d red
        if bad then errors := errors + 1
        if let some msg := diff then
          IO.eprintln s!"  FAIL parallel-decode: {name} {label}: {msg}"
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
