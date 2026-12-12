import JPEG2000.Image

/-!
# Public decoder benchmark (Plan.md §§6 and 8.4, T.800 Annexes B, D–G and I)

`--one INPUT REDUCE OUTPUT` decodes once, through the public image API, and writes
8-bit interleaved colours including opacity. `--native-pass INPUT REDUCE [MODE]` times the
public `decodeCodestream`. `--stage-pass INPUT REDUCE [MODE]` times a separate, measurement-only
replica of `Decode.nativeFromHeader` (task 8.1c): the same production functions, called in the
same order, with a clock around each stage inside the checked centred-tile path
(`Decode.centeredTile` → `TileDispatch.tile` → `ReversibleDispatch.tileComp` /
`IrreversibleDispatch.component` → `WideAssembly.visitDecoded` → `Parallel.fold`). It separates
Tier-1 and dequantisation per code-block, inverse 5/3 and 9/7, MCT and G.1 placement, and counts
compact attempts and wide retries with the stage that refused the compact precision.

`MODE` is `default` (the default `Limits`, so `Parallel.fold` batches Tier-1 records on
`Task.spawn`) or `serial` (`tier1BatchSize := 1`: every value below four selects the serial
array fold and spawns no task). The manifest CLI delegates to scripts/bench-decode.py.
-/

namespace JPEG2000.Bench.Decode

open JPEG2000 JPEG2000.Header JPEG2000.TilePart JPEG2000.Bytes JPEG2000.Tier2.Geometry
open JPEG2000.Tier2.Packet

-- Keep the thunk evaluation inside the two clock reads in the compiled benchmark.
@[noinline] private def timed {α : Type} (f : Unit → Except Error α) : IO (α × Nat) := do
  let start ← IO.monoNanosNow
  let value ← IO.ofExcept (f ())
  let stop ← IO.monoNanosNow
  return (value, stop - start)

/-- Time `f x` without throwing. `x` is passed as an owned argument so a uniquely held
destination stays unique, and the second clock read happens inside the branch on the result,
so the compiler cannot sink the pure computation past it. -/
@[noinline] def clock {σ α : Type} (f : σ → Except Error α) (x : σ) : IO (Except Error α × Nat) := do
  let start ← IO.monoNanosNow
  match f x with
  | .ok a =>
    let stop ← IO.monoNanosNow
    return (.ok a, stop - start)
  | .error e =>
    let stop ← IO.monoNanosNow
    return (.error e, stop - start)

/-- `clock` for the `Option`-valued checked lifting kernels. -/
@[noinline] def clockOpt {σ α : Type} (f : σ → Option α) (x : σ) : IO (Option α × Nat) := do
  let start ← IO.monoNanosNow
  match f x with
  | some a =>
    let stop ← IO.monoNanosNow
    return (some a, stop - start)
  | none =>
    let stop ← IO.monoNanosNow
    return (none, stop - start)

private def writeImage (path : System.FilePath) (data : ByteArray) (reduce : Nat) : IO Unit := do
  let (img, decodeNs) ← timed fun _ => decode {} data { reduce }
  let channels := (img.outChannels true).size
  let header := match channels with
    | 1 => s!"P5\n{img.width} {img.height}\n255\n"
    | 3 => s!"P6\n{img.width} {img.height}\n255\n"
    | _ => s!"P7\nWIDTH {img.width}\nHEIGHT {img.height}\nDEPTH {channels}\nMAXVAL 255\nENDHDR\n"
  let nativeSamples := img.decoded.comps.foldl (fun n c => n + c.width * c.height) 0
  let (out, packNs) ← timed fun _ => img.interleaved8 {} (withAlpha := true) (mode := .opj)
  IO.FS.withFile path .write fun h => do
    h.write header.toUTF8
    h.write out
  IO.println s!"{decodeNs} {packNs} {nativeSamples}"

/-- Accumulated stage clocks (ns) and counters of one stage pass. -/
structure Stats where
  /-- Reduction check and main/tile-part header parse. -/
  parse : Nat := 0
  /-- `NativeOutput.allocOutput`. -/
  outAlloc : Nat := 0
  /-- PPM index, header streams and `decodeWithStream`. -/
  tier2 : Nat := 0
  /-- `Layout.ofHeader`, the tile work check and component plane allocation. -/
  layout : Nat := 0
  /-- Tier-1 in compact attempts (per block serially; per window spawn+join in parallel). -/
  t1Compact : Nat := 0
  /-- Tier-1 in wide reconstruction. -/
  t1Wide : Nat := 0
  /-- Compact dequantisation (ordered placement of each block). -/
  dqCompact : Nat := 0
  /-- Wide dequantisation. -/
  dqWide : Nat := 0
  /-- Checked compact inverse 5/3 (`DWT53.idwt53Fast`). -/
  dwt53Compact : Nat := 0
  /-- Wide inverse 5/3 (`ReversibleDispatch.wideSource`). -/
  dwt53Wide : Nat := 0
  /-- Checked compact inverse 9/7 (`IrreversibleDispatch.compactSpatial`). -/
  dwt97Compact : Nat := 0
  /-- Wide inverse 9/7 (`WideDWT97.idwt97`). -/
  dwt97Wide : Nat := 0
  /-- `TileDispatch.sources`: RCT or ICT, compact or wide. -/
  mct : Nat := 0
  /-- `NativeOutput.writeTile`: G.1 DC shift, clamp and placement. -/
  place : Nat := 0
  /-- Code-block records decoded by compact Tier-1 attempts. -/
  blocksCompact : Nat := 0
  /-- Code-block records decoded by wide Tier-1. -/
  blocksWide : Nat := 0
  /-- Tier-1 windows dispatched to tasks. -/
  windows : Nat := 0
  /-- Tile-components reconstructed. -/
  comps : Nat := 0
  /-- Tile-components that needed the wide path. -/
  retries : Nat := 0
  /-- Wide retries caused by a compact Tier-1 or range error. -/
  retryTier1 : Nat := 0
  /-- Wide retries caused by dequantisation beyond the compact precision. -/
  retryDequant : Nat := 0
  /-- Wide retries caused by checked lifting overflow. -/
  retryDwt : Nat := 0
  /-- Wide retries refused before any compact work (level or rectangle guard, allocation). -/
  retryGuard : Nat := 0
  /-- Clocked time spent in compact attempts that were then discarded. -/
  wasted : Nat := 0
  /-- Tiles with a colour transform. -/
  mctTiles : Nat := 0
  /-- Tiles whose colour transform took the wide or lazy-view path. -/
  mctWide : Nat := 0

/-- Which stage refused a compact attempt. -/
inductive Fail where
  | tier1 | dequant | dwt | guard

private def selected (cb : CodeBlock) := cb.numPasses != 0 && !rectEmpty cb.geom.rect

private def addT1 (st : IO.Ref Stats) (wide : Bool) (ns : Nat) : IO Unit :=
  st.modify fun s => if wide then { s with t1Wide := s.t1Wide + ns } else { s with t1Compact := s.t1Compact + ns }

private def addDq (st : IO.Ref Stats) (wide : Bool) (ns : Nat) : IO Unit :=
  st.modify fun s => if wide then { s with dqWide := s.dqWide + ns } else { s with dqCompact := s.dqCompact + ns }

private def addBlocks (st : IO.Ref Stats) (wide : Bool) (n w : Nat) : IO Unit :=
  st.modify fun s =>
    if wide then { s with blocksWide := s.blocksWide + n, windows := s.windows + w }
    else { s with blocksCompact := s.blocksCompact + n, windows := s.windows + w }

/-- A prepared Tier-1 job, as `WideAssembly.visitDecoded` builds it. -/
abbrev Job (β : Type) := Option (CodeBlock × Except Error β)

private def jobFailed {β : Type} : Job β → Bool
  | some (_, .error _) => true
  | _ => false

/-- Ordered placement of joined jobs (`ready.foldlM commit`). The destination is threaded as
the sole owned argument of each step, so it stays uniquely referenced. -/
def commitAll {σ β : Type} (st : IO.Ref Stats) (wide : Bool) (commit : σ → Job β → Except Error σ) :
    List (Job β) → σ → IO (Except (Error × Bool) σ)
  | [], acc => return .ok acc
  | job :: rest, acc => do
    let (next, ns) ← clock (fun z => commit z job) acc
    addDq st wide ns
    match next with
    | .ok v => commitAll st wide commit rest v
    | .error e => return .error (e, jobFailed job)

/-- Serial `Array.foldlM (fun z x => commit z (prepare x))`, clocking each preparation and
each placement. -/
def serialBand {σ β : Type} (st : IO.Ref Stats) (wide : Bool) (prepare : CodeBlock → Job β)
    (commit : σ → Job β → Except Error σ) : List CodeBlock → σ → IO (Except (Error × Bool) σ)
  | [], acc => return .ok acc
  | cb :: rest, acc => do
    let (job, ns) ← clockOpt (fun c => some (prepare c)) cb
    addT1 st wide ns
    let job := job.getD none
    let (next, ns) ← clock (fun z => commit z job) acc
    addDq st wide ns
    match next with
    | .ok v => serialBand st wide prepare commit rest v
    | .error e => return .error (e, jobFailed job)

/-- `Parallel.windows`: launch each window with `Parallel.spawnPairs`, join it (clocked as
Tier-1 wall time), then place its results in order. -/
def windowBand {σ β : Type} (st : IO.Ref Stats) (wide : Bool) (prepare : CodeBlock → Job β)
    (commit : σ → Job β → Except Error σ) : List (List CodeBlock) → σ → IO (Except (Error × Bool) σ)
  | [], acc => return .ok acc
  | chunk :: rest, acc => do
    let (ready, ns) ← clock (fun (c : List CodeBlock) =>
      .ok ((Parallel.spawnPairs prepare c).flatMap (·.get))) chunk
    addT1 st wide ns
    let ready := match ready with | .ok v => v | .error _ => []
    match ← commitAll st wide commit ready acc with
    | .ok v => windowBand st wide prepare commit rest v
    | .error e => return .error e

/-- One band of `WideAssembly.visitDecoded`: `Parallel.foldWhen (Parallel.worthSpawning …)` on
its block records. -/
def foldBand {σ β : Type} (st : IO.Ref Stats) (L : Limits) (wide : Bool) (r : Nat) (bo : BandOut)
    (decode : Nat → Band → CodeBlock → Except Error β)
    (place : σ → Nat → Band → CodeBlock → β → Except Error σ) (acc : σ) :
    IO (Except (Error × Bool) σ) := do
  let prepare : CodeBlock → Job β := fun cb => if selected cb then some (cb, decode r bo.band cb) else none
  let commit : σ → Job β → Except Error σ := fun dst job => match job with
    | none => .ok dst
    | some (cb, result) => result >>= place dst r bo.band cb
  let xs := bo.blocks
  let w := Parallel.width L
  if Parallel.worthSpawning xs ∧ 4 ≤ w ∧ 4 ≤ xs.size then
    let chunks := (List.range ((xs.size + w - 1) / w)).map fun k => xs[k * w...(k * w + w)].toList
    addBlocks st wide (xs.filter selected).size chunks.length
    windowBand st wide prepare commit chunks acc
  else
    addBlocks st wide (xs.filter selected).size 0
    serialBand st wide prepare commit xs.toList acc

/-- Measurement replica of `WideAssembly.visitDecoded` with `Parallel.fold` expanded: the same
`prepare` (Tier-1) and ordered `commit` (dequantisation) closures, the same windows of
`Parallel.width L` records launched as `Parallel.spawnPairs` and joined before placement.
Returns the production result and whether a failure came from Tier-1 (`true`). -/
def visitTimed {α β : Type} (st : IO.Ref Stats) (L : Limits) (wide : Bool) (nl : Nat)
    (precs : Array (Array PrecinctOut)) (init : α) (decode : Nat → Band → CodeBlock → Except Error β)
    (place : α → Nat → Band → CodeBlock → β → Except Error α) : IO (Except (Error × Bool) α) :=
  let bands := (List.range (min (nl + 1) precs.size)).flatMap fun r =>
    (precs.getD r #[]).toList.flatMap fun prec => prec.bands.toList.map fun bo => (r, bo)
  go bands init
where
  /-- Thread the destination through the bands in traversal order. -/
  go : List (Nat × BandOut) → α → IO (Except (Error × Bool) α)
    | [], acc => return .ok acc
    | (r, bo) :: rest, acc => do
      match ← foldBand st L wide r bo decode place acc with
      | .ok v => go rest v
      | .error e => return .error e

private def addLayout (st : IO.Ref Stats) (ns : Nat) : IO Unit :=
  st.modify fun s => { s with layout := s.layout + ns }

/-- Replica of `WideAssembly.tileComp` (wide Tier-1 and dequantisation). -/
def wideBands (st : IO.Ref Stats) (L : Limits) (data : ByteArray) (tc : TileCompGeom)
    (depth F reduce : Nat) (precs : Array (Array PrecinctOut)) : IO (Except Error WideQuant.Plane) := do
  let p := tc.params
  if reduce > p.levels then
    return .error (.unsupported Assemble.loc
      s!"resolution reduction {reduce} exceeds the {p.levels} decomposition levels of a tile-component")
  if let .error e := L.check Assemble.loc .decompLevels p.levels then return .error e
  let rect := Assemble.reduceRect tc.rect reduce
  if let .error e := L.check Assemble.loc .workSamples (rectArea rect) then return .error e
  let (plane, ns) ← clock (WideQuant.zeroChecked L) rect
  addLayout st ns
  let .ok plane := plane | return plane
  let out ← visitTimed st L true (p.levels - reduce) precs plane (WideAssembly.decodeBlock data p)
    fun dst r b cb cells => WideQuant.dequantBlock L dst p depth reduce r b cb.geom.rect F cells
  return out.mapError (·.1)

private def retry (st : IO.Ref Stats) (k : Fail) (wasted : Nat) : IO Unit :=
  let one (b : Bool) := if b then 1 else 0
  let (a, b, c, d) := match k with
    | .tier1 => (1, 0, 0, 0) | .dequant => (0, 1, 0, 0) | .dwt => (0, 0, 1, 0) | .guard => (0, 0, 0, one true)
  st.modify fun s =>
    { s with
      retries := s.retries + 1, wasted := s.wasted + wasted, retryTier1 := s.retryTier1 + a,
      retryDequant := s.retryDequant + b, retryDwt := s.retryDwt + c, retryGuard := s.retryGuard + d }

/-- Replica of `ReversibleDispatch.compactPlane?`/`narrow`: `.ok p` on success, otherwise the
stage that sent the component to wide reconstruction. -/
def revCompact (st : IO.Ref Stats) (L : Limits) (data : ByteArray) (tc : TileCompGeom)
    (depth F reduce : Nat) (precs : Array (Array PrecinctOut)) : IO (Except Fail Plane) := do
  let p := tc.params
  unless reduce ≤ p.levels && p.levels ≤ L.maxDecompLevels do return .error .guard
  let r := Assemble.reduceRect tc.rect reduce
  unless r.x0 ≤ r.x1 && r.y0 ≤ r.y1 do return .error .guard
  let nl := p.levels - reduce
  let rect := Assemble.reduceRect tc.rect reduce
  let (plane, ns) ← clock (fun (w, h) => Plane.zeroChecked L Assemble.loc w h) (rect.width, rect.height)
  addLayout st ns
  let .ok plane := plane | return .error .guard
  let out ← visitTimed st L false nl precs (plane, 0) (ReversibleDispatch.checkedBlock data p)
      fun (dst, sat) r b cb o => do
    let q := Spec.Quant.bandQuant p depth r b
    let (pl, ok) ← Quant.dequantBlock dst rect nl r b cb.geom.rect q F o
    return (pl, if ok then sat else sat+1)
  match out with
  | .error (_, t1) => return .error (if t1 then .tier1 else .dequant)
  | .ok (pl, sat) =>
    if sat ≠ 0 then return .error .dequant
    let (q, ns) ← clockOpt (fun pl => DWT53.idwt53Fast pl rect nl) pl
    st.modify fun s => { s with dwt53Compact := s.dwt53Compact + ns }
    match q with
    | some q => return .ok q
    | none => return .error .dwt

/-- Replica of `ReversibleDispatch.tileComp`. -/
def revComp (st : IO.Ref Stats) (L : Limits) (data : ByteArray) (tc : TileCompGeom)
    (depth F reduce : Nat) (precs : Array (Array PrecinctOut)) : IO (Except Error NativeOutput.Source) := do
  if tc.params.transform != .reversible53 then
    return .error (.malformed Assemble.loc "expected a reversible tile-component")
  st.modify fun s => { s with comps := s.comps + 1 }
  let t0 ← IO.monoNanosNow
  match ← revCompact st L data tc depth F reduce precs with
  | .ok p => return .ok (.plane p)
  | .error k =>
    retry st k ((← IO.monoNanosNow) - t0)
    match ← wideBands st L data tc depth F reduce precs with
    | .error e => return .error e
    | .ok p =>
    let (src, ns) ← clock (ReversibleDispatch.wideSource L · (tc.params.levels - reduce)) p
    st.modify fun s => { s with dwt53Wide := s.dwt53Wide + ns }
    return src

/-- Replica of `IrreversibleDispatch.tryCompact` (`compactBands` then `compactSpatial`). -/
def irrevCompact (st : IO.Ref Stats) (L : Limits) (data : ByteArray) (tc : TileCompGeom)
    (depth F reduce : Nat) (ps : Array (Array PrecinctOut)) :
    IO (Except Fail IrreversibleDispatch.Spatial) := do
  if (L.check Assemble.loc .decompLevels (max reduce tc.params.levels)).toBool = false then
    return .error .guard
  let r := Assemble.reduceRect tc.rect reduce
  let nl := tc.params.levels - reduce
  let (p, ns) ← clock (fun (w, h) => Plane.zeroChecked L Assemble.loc w h) (r.width, r.height)
  addLayout st ns
  let .ok p := p | return .error .guard
  let prepare := fun res b (cb : CodeBlock) => do
    if !cb.segments.all (fun s => s.ranges.all (fun rg => rg.offset + rg.length ≤ data.size)) then
      throw (.malformed Tier1.tier1Loc "code-block data range outside the buffer")
    Assemble.decodeBlock data tc.params res b cb
  let out ← visitTimed st L false nl ps p prepare fun dst res b cb block => do
    let q := Spec.Quant.bandQuant tc.params depth res b
    let (out, ok) ← Quant.dequantBlock dst r nl res b cb.geom.rect q F block
    if ok then return out
    throw (.unsupported Assemble.loc "dequantised coefficient exceeds compact precision")
  match out with
  | .error (_, t1) => return .error (if t1 then .tier1 else .dequant)
  | .ok p =>
    let (q, ns) ← clockOpt (fun p => IrreversibleDispatch.compactSpatial p r nl F) p
    st.modify fun s => { s with dwt97Compact := s.dwt97Compact + ns }
    match q with
    | some q => return .ok q
    | none => return .error .dwt

/-- Replica of `IrreversibleDispatch.component` with `allowCompact := true`. -/
def irrevComp (st : IO.Ref Stats) (L : Limits) (data : ByteArray) (tc : TileCompGeom)
    (depth F reduce : Nat) (ps : Array (Array PrecinctOut)) :
    IO (Except Error IrreversibleDispatch.Spatial) := do
  if tc.params.transform != .irreversible97 then
    return .error (.unsupported Assemble.loc "irreversible reconstruction requires the 9/7 transform")
  if reduce > tc.params.levels then
    return .error (.unsupported Assemble.loc "resolution reduction exceeds tile-component levels")
  if let .error e := L.check Assemble.loc .decompLevels tc.params.levels then return .error e
  let r := Assemble.reduceRect tc.rect reduce
  if r.x1 < r.x0 ∨ r.y1 < r.y0 then return .error (.malformed Assemble.loc "inverted component rectangle")
  let nl := tc.params.levels - reduce
  st.modify fun s => { s with comps := s.comps + 1 }
  let t0 ← IO.monoNanosNow
  match ← irrevCompact st L data tc depth F reduce ps with
  | .ok q => return .ok q
  | .error k =>
    retry st k ((← IO.monoNanosNow) - t0)
    match ← wideBands st L data tc depth F reduce ps with
    | .error e => return .error e
    | .ok bands =>
    let (q, ns) ← clock (WideDWT97.idwt97 L · nl) bands
    st.modify fun s => { s with dwt97Wide := s.dwt97Wide + ns }
    return q.map fun q => .wide ⟨q, F⟩

/-- Replica of `TileDispatch.component`. -/
def component (st : IO.Ref Stats) (L : Limits) (h : Header) (data : ByteArray) (g : Progression.Layout)
    (coding : Coding) (store : Option TileCodeBlocks) (c : Fin g.numComps) (reduce : Nat) :
    IO (Except Error TileDispatch.Spatial) := do
  let tc := g.comp c
  let precs := (store.map (·.comps.getD c #[])).getD #[]
  let depth := (h.siz.components.getD c default).depth.toNat
  let F := Assemble.fracBitsOf h.siz (coding.mctApplies h.siz) c
  match tc.params.transform with
  | .reversible53 => return (← revComp st L data tc depth F reduce precs).map .rev
  | .irreversible97 => return (← irrevComp st L data tc depth F reduce precs).map .irrev

/-- Replica of `Decode.centeredTile` / `TileDispatch.tile`. -/
def centeredTile (st : IO.Ref Stats) (L : Limits) (h : Header) (data : ByteArray) (reduce t : Nat)
    (tcb : Option TileCodeBlocks) : IO Decode.CenteredTile := do
  let ((g, coding), ns) ← timed fun _ => do
    let (g, coding) ← Progression.Layout.ofHeader h t
    L.check Assemble.loc .workSamples (g.comps.foldl (fun n tc =>
      n + rectArea (Assemble.reduceRect tc.rect reduce)) 0)
    return (g, coding)
  addLayout st ns
  let mut ps : Array TileDispatch.Spatial := #[]
  for hc : i in [0:g.numComps] do
    let s ← IO.ofExcept (← component st L h data g coding tcb ⟨i, hc.upper⟩ reduce)
    ps := ps.push s
  let mct := coding.mctApplies h.siz
  let (srcs, ns) ← clock (TileDispatch.sources L mct) ps
  let srcs ← IO.ofExcept srcs
  let wideMct := mct && match srcs[0]? with | some (NativeOutput.Source.exact ..) => true | _ => false
  let m := if mct then 1 else 0
  let mw := if wideMct then 1 else 0
  st.modify fun s =>
    { s with
      mct := s.mct + ns, mctTiles := s.mctTiles + m, mctWide := s.mctWide + mw }
  return ⟨g, coding, srcs, 0⟩

/-- Limits of a pass mode: `serial` disables batched Tier-1 tasks. -/
def limitsOf : String → IO Limits
  | "default" => pure {}
  | "serial" => pure { tier1BatchSize := 1 }
  | m => throw (IO.userError s!"unknown mode {m} (expected default or serial)")

-- Mirror Decode.nativeFromHeader and Decode.withTiles stage by stage.
private def stagePass (data : ByteArray) (reduce : Nat) (L : Limits) : IO Unit := do
  let st ← IO.mkRef ({} : Stats)
  let start ← IO.monoNanosNow
  let (h, parseNs) ← timed fun _ => do
    L.check Decode.loc .decompLevels reduce
    Header.parse L data
  let (initial, allocNs) ← timed fun _ => NativeOutput.allocOutput L h.siz reduce
  let mut planes := initial
  let (idx, indexNs) ← timed fun _ =>
    if h.ppm.segments.isEmpty then pure #[] else Tier2.Headers.ppmChunkIndex L h
  let mut packetNs := indexNs
  let mut j := 0
  let mut passes := 0
  for t in [0:numTiles h.siz] do
    let mut store := none
    if let some tp := h.tiles[j]? then
      if tp.index == t then
        let (x, ns) ← timed fun _ => do
          let hs ← Tier2.Headers.headerStreamAt h data tp (idx.getD j #[])
          Tier2.Headers.decodeWithStream L h data tp hs passes
        store := some x
        passes := passes + x.passes
        j := j + 1
        packetNs := packetNs + ns
    let tile ← centeredTile st L h data reduce t store
    let (next, ns) ← clock (fun dst =>
      NativeOutput.writeTile L h.siz reduce tile.layout tile.coding dst tile.sources) planes
    planes ← IO.ofExcept next
    st.modify fun s => { s with place := s.place + ns }
  let stop ← IO.monoNanosNow
  let samples := planes.foldl (fun n p => n + p.rect.width * p.rect.height) 0
  let s ← st.get
  let fields : List (String × Nat) := [("parse", parseNs), ("alloc", allocNs), ("tier2", packetNs),
    ("layout", s.layout), ("t1c", s.t1Compact), ("t1w", s.t1Wide), ("dqc", s.dqCompact),
    ("dqw", s.dqWide), ("d53c", s.dwt53Compact), ("d53w", s.dwt53Wide), ("d97c", s.dwt97Compact),
    ("d97w", s.dwt97Wide), ("mct", s.mct), ("place", s.place), ("wall", stop - start),
    ("blocksc", s.blocksCompact), ("blocksw", s.blocksWide), ("windows", s.windows),
    ("comps", s.comps), ("retries", s.retries), ("rt1", s.retryTier1), ("rdq", s.retryDequant),
    ("rdwt", s.retryDwt), ("rguard", s.retryGuard), ("wasted", s.wasted),
    ("mcttiles", s.mctTiles), ("mctwide", s.mctWide), ("samples", samples)]
  IO.println (" ".intercalate (fields.map fun (k, v) => s!"{k}={v}"))

private def reduction (arg : String) : IO Nat :=
  match arg.toNat? with
  | some n => pure n
  | none => throw (IO.userError "expected a nonnegative reduction")

end JPEG2000.Bench.Decode

open JPEG2000.Bench.Decode in
/-- Benchmark entry point. The manifest driver starts this executable afresh for each pass. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["--one", path, r, output] =>
    writeImage output (← IO.FS.readBinFile path) (← reduction r)
    return 0
  | "--stage-pass" :: path :: r :: mode =>
    stagePass (← IO.FS.readBinFile path) (← reduction r) (← limitsOf (mode.headD "default"))
    return 0
  | "--native-pass" :: path :: r :: mode =>
    let data ← IO.FS.readBinFile path
    let reduce ← reduction r
    let L ← limitsOf (mode.headD "default")
    let (img, ns) ← timed fun _ => JPEG2000.decodeCodestream L data reduce
    let samples := img.comps.foldl (fun n c => n + c.width * c.height) 0
    IO.println s!"{ns} {samples}"
    return 0
  | _ =>
    let binary ← IO.appPath
    let binDir := binary.parent.getD "."
    let driver := binDir / ".." / ".." / ".." / "scripts" / "bench-decode.py"
    let child ← IO.Process.spawn { cmd := "python3", args :=
      #["-I", driver.toString, "compare", "--binary", binary.toString] ++ args.toArray }
    child.wait
