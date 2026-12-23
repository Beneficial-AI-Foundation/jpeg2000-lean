import JPEG2000.Assemble
import JPEG2000.Tier1.WideSegments
import JPEG2000.WideQuant
import JPEG2000.Parallel

/-!
# Wide tile-component coefficients (Plan.md §§4, 5.1, 5.4, 7; T.800 B.6–B.10, D, E, H)

The packet store supplies the codeword and band geometry. One checked, zero-initialised
Mallat plane is threaded through the retained code-blocks up to the inverse DWT boundary.
-/

namespace JPEG2000.WideAssembly

open Header Tier2.Geometry Tier2.Packet

/-- Gather the packet pieces in codeword order and decode their exact pass counts in
the signalled style. Check the original ranges before gathering a fragmented segment. -/
def decodeBlock (data : ByteArray) (p : CompParams) (r : Nat) (b : Band) (cb : CodeBlock) :
    Except Error (Array Tier1.WidePlain.Cell) := do
  if !cb.segments.all (fun s => s.ranges.all (fun rg => rg.offset + rg.length ≤ data.size)) then
    throw (.malformed Tier1.tier1Loc "code-block data range outside the buffer")
  let (buf, segs) := Assemble.tier1Input data cb
  Tier1.WideSegments.decodeCodeBlockSegs buf segs cb.geom.rect.width cb.geom.rect.height b
    p.cbStyle (bandMb p r b + p.roiShift) (if cb.included then cb.zeroBitPlanes else 0)

/-- Traverse retained packet blocks in the order of tile reconstruction. Missing precincts,
empty rectangles and blocks without coding passes leave the accumulator untouched. -/
@[inline] def visitBlocks {α : Type} (nl : Nat) (precs : Array (Array PrecinctOut)) (init : α)
    (step : α → Nat → Band → CodeBlock → Except Error α) : Except Error α := do
  let mut acc := init
  for r in [0:min (nl + 1) precs.size] do
    for prec in precs.getD r #[] do
      for bo in prec.bands do
        for cb in bo.blocks do
          if cb.numPasses != 0 && !rectEmpty cb.geom.rect then
            acc ← step acc r bo.band cb
  return acc

private def selected (cb : CodeBlock) := cb.numPasses != 0 && !rectEmpty cb.geom.rect

/-- Decode active Tier-1 records after Tier-2 and place the results in serial traversal order.
Both the packed attempt and the wide retry take their inputs from the original packet store.
A band opens task windows only when `Parallel.worthSpawning` accepts its records (8.3c).
The compiled decoder runs `visitSlide` instead (8.3d). -/
def visitDecoded {α β : Type} (L : Limits) (nl : Nat) (precs : Array (Array PrecinctOut))
    (init : α) (decode : Nat → Band → CodeBlock → Except Error β)
    (place : α → Nat → Band → CodeBlock → β → Except Error α) : Except Error α := do
  let mut acc := init
  for r in [0:min (nl + 1) precs.size] do
    for prec in precs.getD r #[] do
      for bo in prec.bands do
        let prepare := fun cb => if selected cb then some (cb, decode r bo.band cb) else none
        acc ← Parallel.foldWhen (Parallel.worthSpawning bo.blocks) L prepare (fun dst job => match job with
          | none => .ok dst
          | some (cb, result) => result >>= place dst r bo.band cb) bo.blocks acc
  return acc

/-- Equality of the batched and serial packet walks on every store and initial destination. -/
theorem visitDecoded_eq {α β : Type} (L : Limits) (nl : Nat) (ps : Array (Array PrecinctOut))
    (init : α) (decode : Nat → Band → CodeBlock → Except Error β)
    (place : α → Nat → Band → CodeBlock → β → Except Error α) :
    visitDecoded L nl ps init decode place = visitBlocks nl ps init
      (fun dst r b cb => decode r b cb >>= place dst r b cb) := by
  simp only [visitDecoded, visitBlocks, Parallel.foldWhen_eq, bind_pure]
  congr 1
  funext r a
  congr 1
  congr 1
  funext pr a
  congr 1
  congr 1
  funext bo a
  congr 1
  rw [← Array.foldlM_toList, ← Array.forIn_toList]
  generalize bo.blocks.toList = xs
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    cases h : selected x <;>
      simp only [List.foldlM_cons, List.forIn_cons, selected,
        show (x.numPasses != 0 && !rectEmpty x.geom.rect) = _ from h, Bool.false_eq_true, ↓reduceIte]
    · exact ih a
    · cases h' : (decode r bo.band x >>= place a r bo.band x) <;> first | rfl | apply ih

/-! ### Sliding window over a whole tile-component (task 8.3d)

`visitDecoded` joins its task window in every band of every precinct. The compiled
`visitSlide` lists the coded records of all bands first and folds them with
`Parallel.foldSlide`, whose read-ahead crosses band and resolution boundaries. -/

/-- A coded record with its resolution and band. -/
abbrev Record := Nat × Band × CodeBlock

/-- The records Tier-1 decodes, in packet traversal order. -/
def records (nl : Nat) (precs : Array (Array PrecinctOut)) : List Record :=
  (List.range (min (nl + 1) precs.size)).flatMap fun r =>
    (precs.getD r #[]).toList.flatMap fun prec =>
      prec.bands.toList.flatMap fun bo =>
        (bo.blocks.toList.filter selected).map fun cb => (r, bo.band, cb)

/-- `visitDecoded` with one sliding window for the component. -/
def visitSlide {α β : Type} (L : Limits) (nl : Nat) (precs : Array (Array PrecinctOut))
    (init : α) (decode : Nat → Band → CodeBlock → Except Error β)
    (place : α → Nat → Band → CodeBlock → β → Except Error α) : Except Error α :=
  Parallel.foldSlide L (fun x => Parallel.codedBytes x.2.2)
    (fun (x : Record) => (x, decode x.1 x.2.1 x.2.2))
    (fun dst (y : Record × Except Error β) => y.2 >>= place dst y.1.1 y.1.2.1 y.1.2.2)
    (records nl precs) init

private theorem foldlM_flatMap {α γ δ : Type} (xs : List γ) (h : γ → List δ)
    (g : α → δ → Except Error α) (s : α) :
    (xs.flatMap h).foldlM g s = xs.foldlM (fun s x => (h x).foldlM g s) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.foldlM_append, List.foldlM_cons, ih]

/-- The compiled decoder runs `visitSlide`; every proof about `visitDecoded` is unchanged. -/
@[csimp] theorem visitDecoded_eq_slide : @visitDecoded = @visitSlide := by
  funext α β L nl ps init decode place
  rw [visitDecoded_eq, visitSlide, Parallel.foldSlide_eq]
  simp only [records, foldlM_flatMap, List.foldlM_map, visitBlocks, bind_pure,
    Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, ← List.range_eq_range', ← Array.forIn_toList]
  have each {γ : Type} (xs : List γ) (b : γ → α → Except Error (ForInStep α))
      (g : α → γ → Except Error α) (h : ∀ x s, b x s = (.yield <$> g s x)) (s : α) :
      forIn xs s b = xs.foldlM g s := by
    induction xs generalizing s with
    | nil => rfl
    | cons x xs ih =>
      rw [List.forIn_cons, h, List.foldlM_cons]
      cases g s x with
      | error => rfl
      | ok v => exact ih v
  refine each _ _ _ (fun r s => ?_) _
  rw [each _ _ (fun s prec => prec.bands.toList.foldlM (fun s bo =>
    (bo.blocks.toList.filter selected).foldlM (fun s cb =>
      decode r bo.band cb >>= place s r bo.band cb) s) s) (fun prec s => ?_)]
  · rfl
  rw [each _ _ (fun s bo => (bo.blocks.toList.filter selected).foldlM (fun s cb =>
      decode r bo.band cb >>= place s r bo.band cb) s) (fun bo s => ?_)]
  · rfl
  rw [each _ _ (fun s cb => if selected cb then decode r bo.band cb >>= place s r bo.band cb
    else pure s) (fun cb s => ?_), List.foldlM_filter]
  · rfl
  by_cases h : (cb.numPasses != 0 && !rectEmpty cb.geom.rect) = true
  · simp only [selected, h, ↓reduceIte]
    cases (decode r bo.band cb >>= place s r bo.band cb) <;> rfl
  · simp only [selected, h]
    rfl

/-- Wide coefficient assembly for one component of the parsed Tier-2 tile store.
`F` is the tile's irreversible working precision. The reversible kernel uses integers.
The returned rectangle, level count `tc.params.levels - reduce` and sample array are the
inputs to the inverse wavelet transform. -/
def tileComp (L : Limits) (data : ByteArray) (tc : TileCompGeom) (depth F reduce : Nat)
    (precs : Array (Array PrecinctOut)) : Except Error WideQuant.Plane := do
  let p := tc.params
  if reduce > p.levels then
    throw (.unsupported Assemble.loc
      s!"resolution reduction {reduce} exceeds the {p.levels} decomposition levels of a tile-component")
  L.check Assemble.loc .decompLevels p.levels
  let rect := Assemble.reduceRect tc.rect reduce
  L.check Assemble.loc .workSamples (rectArea rect)
  let plane ← WideQuant.zeroChecked L rect
  visitDecoded L (p.levels - reduce) precs plane (decodeBlock data p) fun dst r b cb cells =>
    WideQuant.dequantBlock L dst p depth reduce r b cb.geom.rect F cells

/-- Select the component and its packets from the parsed tile layout. A missing tile has
an empty packet store. Components participating in the ICT share the working precision
of their largest depth, as in the tile reconstruction loop. -/
def component (L : Limits) (data : ByteArray) (siz : Marker.SIZ) (layout : Progression.Layout)
    (coding : Coding) (store : Option TileCodeBlocks) (c : Fin layout.numComps) (reduce : Nat) :
    Except Error WideQuant.Plane :=
  let tc := layout.comp c
  let depth := (siz.components.getD c default).depth.toNat
  let F := Assemble.fracBitsOf siz (coding.mctApplies siz) c
  let precs := match store with
    | some tile => tile.comps.getD c #[]
    | none => #[]
  tileComp L data tc depth F reduce precs

end JPEG2000.WideAssembly
