import JPEG2000.ReversibleDispatch
import JPEG2000.IrreversibleDispatch

/-!
# Centred tile reconstruction (Plan.md §§3–5, 7; T.800 Annexes B, D, E, F and G)

The effective tile-component coding determines the wavelet and the precision required
for lifting. Keep the irreversible component's scale until the optional colour transform.

The compiled colour step takes the first three planes out of the component array first
(`sourcesFast`, task 8.2m); `sources_eq_fast` proves it equal to `sources`.

The compiled decoder reconstructs the components of a tile with bounded pure tasks
(`tilePar`, Plan.md §6 item 6, task 8.3b); `tile_eq_par` proves it equal to `tile`.
-/

namespace JPEG2000.TileDispatch

open Header NativeOutput Tier2.Packet

/-- One reconstructed component before the optional inverse colour transform. -/
inductive Spatial where
  /-- Integer samples after inverse 5/3. -/
  | rev (s : Source)
  /-- Fixed-point samples after inverse 9/7. -/
  | irrev (s : IrreversibleDispatch.Spatial)

/-- Borrow the packed or exact raster for placement. -/
def Spatial.source : Spatial → Source
  | .rev s => s
  | .irrev s => s.source

/-- Reconstruct the retained resolutions of the selected tile component. -/
def component (L : Limits) (h : Header) (data : ByteArray) (g : Progression.Layout)
    (coding : Coding) (store : Option TileCodeBlocks) (c : Fin g.numComps) (reduce : Nat) :
    Except Error Spatial :=
  match (g.comp c).params.transform with
  | .reversible53 => Spatial.rev <$> ReversibleDispatch.component L data h.siz g coding store c reduce
  | .irreversible97 => Spatial.irrev <$> IrreversibleDispatch.component L data (g.comp c)
      (h.siz.components.getD c default).depth.toNat (Assemble.fracBitsOf h.siz (coding.mctApplies h.siz) c)
      reduce ((store.map (·.comps.getD c #[])).getD #[])

/-- G.2 or G.3 on the first three components. Additional components keep their
own transforms, geometry and scales. -/
def sources (L : Limits) (mct : Bool) (ps : Array Spatial) : Except Error (Array Source) := do
  if !mct then return ps.map Spatial.source
  let rgb ← match ps[0]?, ps[1]?, ps[2]? with
    | some (Spatial.rev y), some (Spatial.rev cb), some (Spatial.rev cr) => ReversibleDispatch.colour L y cb cr
    | some (Spatial.irrev y), some (Spatial.irrev cb), some (Spatial.irrev cr) => do
      let (r,g,b) ← IrreversibleDispatch.ict L y cb cr
      pure (r.source,g.source,b.source)
    | _, _, _ => throw (.malformed (.at .mct) "inconsistent colour transform components")
  return (((ps.map Spatial.source).setIfInBounds 0 rgb.1).setIfInBounds 1 rgb.2.1).setIfInBounds 2 rgb.2.2

/-! ### Component planes handed over to the colour step (task 8.2m)

`sources` reads the first three components while the array `ps` still holds them, so the
in-place inverse RCT (`MCT.map3Cells`) first copies all three planes with the originals alive.
`sourcesFast` overwrites those three entries before the colour step. In a serial decode the
planes are then uniquely held and transformed in place. Planes that come out of a `Task` are
marked shared between threads and are still copied, but no longer kept alive by `ps`: once the
task object is gone, each original is freed as soon as its copy exists. -/

/-- `ReversibleDispatch.colour` followed by the replacement of the first three entries of `rest`.
It stays out of line so that `rest` exists, and the tile's component array is released, before
the colour step starts. -/
@[noinline] def colourInto (L : Limits) (rest : Array Source) (y cb cr : Source) :
    Except Error (Array Source) := do
  let rgb ← ReversibleDispatch.colour L y cb cr
  return ((rest.setIfInBounds 0 rgb.1).setIfInBounds 1 rgb.2.1).setIfInBounds 2 rgb.2.2

/-- `sources` that empties the first three array entries before the reversible colour step. -/
def sourcesFast (L : Limits) (mct : Bool) (ps : Array Spatial) : Except Error (Array Source) :=
  if mct then
    match ps[0]?, ps[1]?, ps[2]? with
    | some (Spatial.rev y), some (Spatial.rev cb), some (Spatial.rev cr) =>
      let hole := Spatial.rev (.exact 0 0 fun _ => 0)
      colourInto L ((((ps.setIfInBounds 0 hole).setIfInBounds 1 hole).setIfInBounds 2 hole).map
        Spatial.source) y cb cr
    | _, _, _ => sources L mct ps
  else return ps.map Spatial.source

/-- Entries overwritten after the map may be overwritten before it as well. -/
private theorem refill (ps : Array Spatial) (hole : Spatial) (r g b : Source) :
    ((((((ps.setIfInBounds 0 hole).setIfInBounds 1 hole).setIfInBounds 2 hole).map
      Spatial.source).setIfInBounds 0 r).setIfInBounds 1 g).setIfInBounds 2 b =
    (((ps.map Spatial.source).setIfInBounds 0 r).setIfInBounds 1 g).setIfInBounds 2 b := by
  rcases ps with ⟨_ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> simp

/-- The compiled decoder runs `sourcesFast`; every proof about `sources` is unchanged. -/
@[csimp] theorem sources_eq_fast : @sources = @sourcesFast := by
  funext L mct ps
  unfold sourcesFast
  cases mct with
  | false => simp [sources]
  | true =>
    simp only [↓reduceIte]
    split
    · rename_i y cb cr h0 h1 h2
      simp only [sources, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h0, h1, h2, colourInto]
      cases ReversibleDispatch.colour L y cb cr with
      | error => rfl
      | ok rgb => exact congrArg Except.ok (refill ..).symm
    · rfl

/-- Check the combined tile work before allocating the first spatial component. -/
def tile (L : Limits) (h : Header) (data : ByteArray) (g : Progression.Layout) (coding : Coding)
    (store : Option TileCodeBlocks) (reduce : Nat) : Except Error (Array Source) := do
  L.check Assemble.loc .workSamples (g.comps.foldl (fun n tc =>
    n + Tier2.Geometry.rectArea (Assemble.reduceRect tc.rect reduce)) 0)
  let ps ← g.comps.mapFinIdxM fun i _ hi => component L h data g coding store ⟨i, hi⟩ reduce
  sources L (coding.mctApplies h.siz) ps

/-- Reconstructions of whole tile-components that the tile and component windows can run at
once on this image. -/
def outerWidth (L : Limits) (h : Header) (comps : Nat) : Nat :=
  min (Parallel.transformWidth L) (TilePart.numTiles h.siz) * min (Parallel.transformWidth L) comps

/-- Limits for the inside of a component. Eight or more tile-components at once keep the
processors busy, and further Tier-1 tasks only add thread switches, so Tier-1 is serial then. -/
def innerLimits (L : Limits) (h : Header) (comps : Nat) : Limits :=
  if 8 ≤ outerWidth L h comps then { L with tier1BatchSize := 1 } else L

/-- The Tier-1 batch size does not influence a component's result or error. -/
theorem component_batch (L : Limits) (n : Nat) (h : Header) (data : ByteArray)
    (g : Progression.Layout) (coding : Coding) (store : Option TileCodeBlocks)
    (c : Fin g.numComps) (reduce : Nat) :
    component { L with tier1BatchSize := n } h data g coding store c reduce =
      component L h data g coding store c reduce := by
  have wide (tc depth F precs) : WideAssembly.tileComp { L with tier1BatchSize := n } data tc depth F
      reduce precs = WideAssembly.tileComp L data tc depth F reduce precs := by
    simp only [WideAssembly.tileComp, WideAssembly.visitDecoded_eq]; rfl
  have narrow (tc depth F precs) : ReversibleDispatch.narrow { L with tier1BatchSize := n } data tc
      depth F reduce precs = ReversibleDispatch.narrow L data tc depth F reduce precs := by
    simp only [ReversibleDispatch.narrow, WideAssembly.visitDecoded_eq]; rfl
  have bands (tc depth F precs) : IrreversibleDispatch.compactBands { L with tier1BatchSize := n }
      data tc depth F reduce precs =
      IrreversibleDispatch.compactBands L data tc depth F reduce precs := by
    simp only [IrreversibleDispatch.compactBands, WideAssembly.visitDecoded_eq]; rfl
  unfold component
  split
  · simp only [ReversibleDispatch.component, ReversibleDispatch.tileComp,
      ReversibleDispatch.compactPlane?, wide, narrow]
    rfl
  · simp only [IrreversibleDispatch.component, IrreversibleDispatch.tryCompact, wide, bands]
    rfl

/-- Reconstruct up to `Parallel.transformWidth L` tile-components at once (task 8.3b). The
components are joined in SIZ order, so the first failing component supplies the error.
`innerLimits` turns nested Tier-1 tasks off when tiles and components suffice (task 8.3d).
Components of fewer than `Parallel.compTaskSamples` samples on average run on the calling
thread, because a task would cost more than they do (task 9.16). -/
def tilePar (L : Limits) (h : Header) (data : ByteArray) (g : Progression.Layout) (coding : Coding)
    (store : Option TileCodeBlocks) (reduce : Nat) : Except Error (Array Source) := do
  let samples := g.comps.foldl (fun n tc =>
    n + Tier2.Geometry.rectArea (Assemble.reduceRect tc.rect reduce)) 0
  L.check Assemble.loc .workSamples samples
  let inner := innerLimits L h g.numComps
  let ps ← if g.numComps * Parallel.compTaskSamples ≤ samples then
      Parallel.mapList L (fun c => component inner h data g coding store c reduce)
        (List.finRange g.numComps)
    else g.comps.mapFinIdxM fun i _ hi => component inner h data g coding store ⟨i, hi⟩ reduce
  sources L (coding.mctApplies h.siz) ps

/-- The compiled decoder runs `tilePar`; every proof about `tile` applies to it unchanged. -/
@[csimp] theorem tile_eq_par : @tile = @tilePar := by
  funext L h data g coding store reduce
  unfold tile tilePar
  have same : ∀ c, component (innerLimits L h g.numComps) h data g coding store c reduce =
      component L h data g coding store c reduce := fun c => by
    unfold innerLimits
    split
    · exact component_batch ..
    · rfl
  simp only [same]
  rw [Parallel.mapList_eq, ← Parallel.mapFinIdxM_eq g.comps g.numComps rfl]
  simp only [ite_self]

end JPEG2000.TileDispatch
