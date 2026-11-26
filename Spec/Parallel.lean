import Spec.Resources.AssemblyCost

/-!
# Serial reference for the public native decode (Plan.md §§3–6; T.800 Annexes B, D–G)

The assembly meter walks each code-block sequentially and threads the destination
through its successful prefix. Use its value projection inside the normal tile, colour
and output pipeline to compare complete results, including first errors on arbitrary bytes.
-/

namespace JPEG2000.Spec.Parallel

open JPEG2000.Header JPEG2000.Decode JPEG2000.Tier2.Packet

private def serialTile (L : Limits) (h : Header) (data : ByteArray) (red t : Nat)
    (store : Option TileCodeBlocks) : Except Error CenteredTile := do
  let (g,c) ← JPEG2000.Progression.Layout.ofHeader h t
  L.check Assemble.loc .workSamples (g.comps.foldl (fun n tc =>
    n + Tier2.Geometry.rectArea (Assemble.reduceRect tc.rect red)) 0)
  let ps ← g.comps.mapFinIdxM fun i _ hi =>
    (Resources.AssemblyCost.component L h data g c store ⟨i,hi⟩ red).1
  let sources ← JPEG2000.TileDispatch.sources L (c.mctApplies h.siz) ps
  return ⟨g,c,sources,0⟩

private theorem tile_eq {L : Limits} {h : Header} {data : ByteArray} (parsed : Header.parse L data = .ok h)
    (red t : Nat) (store : Option TileCodeBlocks) :
    centeredTile L h data red t store = serialTile L h data red t store := by
  unfold centeredTile serialTile
  cases layout : JPEG2000.Progression.Layout.ofHeader h t with
  | error => rfl
  | ok pair =>
    obtain ⟨g,c⟩ := pair
    have each (i : Fin g.numComps) := (Resources.AssemblyCost.parsed_component_work parsed layout store i red).1
    simp only [Equiv.ok_bind, JPEG2000.TileDispatch.tile, each, bind_assoc]

/-- Public native decoder with the serial Tier-1 assembly meter at every component. -/
def serialCodestream (L : Limits) (data : ByteArray) (red : Nat) : Except Error CodestreamImage := do
  L.check JPEG2000.Decode.loc .decompLevels red
  let h ← Header.parse L data
  let initial ← JPEG2000.NativeOutput.allocOutput L h.siz red
  withTiles L h data initial (serialTile L h data red) (·.saturated)
    (fun dst t => JPEG2000.NativeOutput.writeTile L h.siz red t.layout t.coding dst t.sources)
    fun ds sat => ⟨h,red,ds.map .native,sat⟩

/-- Pure batched Tier-1 at the byte-input API returns the exact serial image or error for
every input, reduction and batch width, including compact refusals and wide retries. -/
theorem decodeCodestream_eq_serial (L : Limits) (data : ByteArray) (red : Nat) :
    decodeCodestream L data red = serialCodestream L data red := by
  unfold decodeCodestream serialCodestream
  cases L.check JPEG2000.Decode.loc .decompLevels red with
  | error => simp only [bind, Except.bind]
  | ok u =>
    cases u
    simp only [Equiv.ok_bind]
    cases parsed : Header.parse L data with
    | error => simp only [bind, Except.bind]
    | ok h =>
      have tiles : centeredTile L h data red = serialTile L h data red := funext fun t =>
        funext fun store => tile_eq parsed red t store
      simp only [Equiv.ok_bind, JPEG2000.Decode.nativeFromHeader, tiles]

end JPEG2000.Spec.Parallel
