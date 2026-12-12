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

/-! ## Parallel tile and component reconstruction (task 8.3b)

The compiled decoder replaces `Decode.withTiles` by `Decode.withTilesPar` and
`TileDispatch.tile` by `TileDispatch.tilePar` (`@[csimp]`). The two replacement theorems
prove equality on the whole `Except` for every argument, so `decodeCodestream_eq_serial`,
C9 and the S3 resource theorems describe the compiled decoder's results unchanged. The
theorems below bound what parallel execution adds: tasks in flight per window, the
storage retained before ordered placement, and the work speculated past the first error. -/

/-- The compiled tile loop and component dispatch return the serial results and errors. -/
theorem compiled_eq_serial :
    @JPEG2000.Decode.withTiles = @JPEG2000.Decode.withTilesPar ∧
      @JPEG2000.TileDispatch.tile = @JPEG2000.TileDispatch.tilePar :=
  ⟨JPEG2000.Decode.withTiles_eq_par, JPEG2000.TileDispatch.tile_eq_par⟩

/-- Component speculation in one tile: with `w = transformWidth L` (at most four), the
windowed dispatch reconstructs at most three components beyond those the serial dispatch
reconstructs up to its first error, and never more than the tile has. Each window spawns
`min w n` tasks and retains at most `w * cap` when every component result costs `cap`. -/
theorem tile_components_bounded (L : Limits) (h : Header) (data : ByteArray)
    (g : JPEG2000.Progression.Layout) (coding : Coding) (store : Option TileCodeBlocks)
    (reduce : Nat) (pos : 0 < JPEG2000.Parallel.transformWidth L)
    (charge : Except Error JPEG2000.TileDispatch.Spatial → Nat) (cap : Nat)
    (bound : ∀ c, charge (JPEG2000.TileDispatch.component L h data g coding store c reduce) ≤ cap) :
    let f := fun c => JPEG2000.TileDispatch.component L h data g coding store c reduce
    let cs := List.finRange g.numComps
    let w := JPEG2000.Parallel.transformWidth L
    JPEG2000.Parallel.windowCalls w pos f cs ≤ JPEG2000.Parallel.serialCalls f cs + 3 ∧
      JPEG2000.Parallel.windowCalls w pos f cs ≤ g.numComps ∧
      ((cs.take w).map fun c => Task.spawn fun _ => f c).length ≤ 4 ∧
      ((((cs.take w).map fun c => Task.spawn fun _ => f c).map (·.get)).map charge).sum ≤ 4 * cap := by
  intro f cs w
  have hw := JPEG2000.Parallel.transformWidth_le L
  have calls := JPEG2000.Parallel.windowCalls_le w pos f cs
  have win := JPEG2000.Parallel.windowMap_window w f charge cap cs (fun c _ => bound c)
  simp only [cs, List.length_finRange] at calls win ⊢
  refine ⟨by omega, calls.2, by omega, Nat.le_trans win.2 (Nat.mul_le_mul_right cap hw.2)⟩

/-- Tile read-ahead on the public grid: the pipeline reads packets and launches the
reconstruction of at most three tiles beyond those the serial loop starts before its
first error. Each window keeps at most four launched tiles, with retained storage at most
`4 * cap` when each launched reconstruction costs at most `cap`. -/
theorem tiles_bounded {P T : Type} (L : Limits) (h : Header) (data : ByteArray)
    (idx : Array (Array Nat)) (initial : P) (tile : Nat → Option TileCodeBlocks → Except Error T)
    (saturated : T → Nat) (write : P → T → Except Error P)
    (pos : 0 < JPEG2000.Parallel.transformWidth L) (charge : Task (Except Error T) → Nat)
    (cap : Nat) (bound : ∀ t s, charge (Task.spawn fun _ => tile t s) ≤ cap)
    (xs : List Nat) (a : Nat × Nat) :
    let w := JPEG2000.Parallel.transformWidth L
    let prod := JPEG2000.Decode.packetStep L h data idx
    let launch := fun (job : Nat × Option TileCodeBlocks) => Task.spawn fun _ => tile job.1 job.2
    let consume := fun s (job : Task (Except Error T)) =>
      job.get >>= JPEG2000.Decode.placeOut saturated write s
    let cons := fun s (job : Nat × Option TileCodeBlocks) =>
      tile job.1 job.2 >>= JPEG2000.Decode.placeOut saturated write s
    JPEG2000.Parallel.pipelineLaunches w pos prod launch consume (List.range (JPEG2000.TilePart.numTiles h.siz))
        (0, 0) (initial, 0) ≤
      JPEG2000.Parallel.serialLaunches prod cons (List.range (JPEG2000.TilePart.numTiles h.siz)) (0, 0) (initial, 0) + 3 ∧
      (JPEG2000.Parallel.produce prod launch (xs.take w) a).1.length ≤ 4 ∧
      (((JPEG2000.Parallel.produce prod launch (xs.take w) a).1).map charge).sum ≤ 4 * cap := by
  intro w prod launch consume cons
  have hw := JPEG2000.Parallel.transformWidth_le L
  have run := JPEG2000.Parallel.pipelineLaunches_le w pos prod launch consume cons
    (fun _ _ => rfl) (List.range (JPEG2000.TilePart.numTiles h.siz)) (0, 0) (initial, 0)
  have win := JPEG2000.Parallel.produce_window w prod launch charge cap
    (fun job => bound job.1 job.2) xs a
  refine ⟨by omega, by omega, Nat.le_trans win.2 (Nat.mul_le_mul_right cap hw.2)⟩

end JPEG2000.Spec.Parallel
