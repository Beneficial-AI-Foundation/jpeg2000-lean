import Spec.LenientReads
import Spec.Resources.Compiled.Image

/-!
# Stage work of the lenient decoder on the tiles that it reads
(Plan.md §3 rule 3, §4 theorems S3 and S5, §6; T.800 A–G)

`stage_work` bounds the stages of the lenient decoder from the first packet to the transformed
coefficients: selection of packed packet headers, tile geometry, packet iteration, packet headers and
bodies, translation of the byte ranges, and the tile-component stages (block traversal, segment
gathering, Tier-1, dequantisation, inverse wavelet). The prices are those of
`Resources.Compiled.Image`, and so are the limits of the stages from `progression` on. The sum runs
over `Lenient.visits`, so it holds for decodes that fail and for tiles read ahead.

`given` is the store that reconstruction receives: the code-blocks read, without the damaged ones.
`given_counts` bounds it by the packet log, and `codestream_tier1` states the Tier-1 bounds alone.

**Not metered here**: the lenient header parser, the scan for damaged code-blocks and their removal,
the output planes with colour and placement, the damage report and the text of its errors.
-/

namespace JPEG2000.Spec.Lenient

open JPEG2000 JPEG2000.Lenient Header TilePart JPEG2000.Progression JPEG2000.Tier2.Packet
open JPEG2000.Tier2.Headers (HeaderStream headerStreamAt)
open Resources
open Resources.PacketTraversal
open Resources.Compiled

/-! ## The store that reconstruction receives -/

/-- The packet store of `Decode.centeredTile` in `Lenient.tile`. -/
def given (data : ByteArray) (g : Layout) (red t : Nat) : Option TileCodeBlocks → Option TileCodeBlocks
  | none => none
  | some x => if (scan data g red t x.blocks {}).total = 0 then some x else some (blank data g x)

/-- `Lenient.tile` reconstructs from `given`, with the strict reconstruction. -/
theorem tile_given {L : Limits} {h : Header} {data : ByteArray} {red t : Nat} {g : Layout} {c : Coding}
    (layout : Layout.ofHeader h t = .ok (g, c)) (a : Option TileCodeBlocks) (r : Report) :
    (Lenient.tile L h data red t a r).map Prod.fst =
      Decode.centeredTile L h data red t (given data g red t a) := by
  cases a with
  | none =>
    unfold Lenient.tile given
    dsimp only
    cases Decode.centeredTile L h data red t none <;> rfl
  | some x =>
    unfold Lenient.tile given
    simp only [layout, bind, Except.bind]
    split
    · cases Decode.centeredTile L h data red t (some x) <;> rfl
    · cases Decode.centeredTile L h data red t (some (blank data g x)) <;> rfl

private theorem total_mapIdx {α β : Type} (xs : Array α) (F : Nat → α → β) (f : β → Nat) (k : α → Nat)
    (le : ∀ i x, f (F i x) ≤ k x) : Census.total (xs.mapIdx F) f ≤ Census.total xs k := by
  have go : ∀ (l : List α) (n : Nat), ((l.zipIdx n).map fun p => f (F p.2 p.1)).sum ≤ (l.map k).sum := by
    intro l
    induction l with
    | nil => intro n; simp
    | cons x l ih =>
      intro n
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons]
      exact Nat.add_le_add (le _ _) (ih _)
  unfold Census.total
  have e : (xs.mapIdx F).toList = xs.toList.zipIdx.map fun p => F p.2 p.1 := by
    apply List.ext_getElem?
    intro i
    simp [List.getElem?_zipIdx, Option.map_map, Function.comp_def]
  rw [e, List.map_map]
  exact go _ 0

private theorem blank_store (data : ByteArray) (g : Layout) (x : TileCodeBlocks) (W : CodeBlock → Nat)
    (zero : ∀ cb, W (CodeBlock.erase cb) ≤ W cb) :
    Census.storeSum W (blank data g x).comps ≤ Census.storeSum W x.comps := by
  unfold blank Census.storeSum
  refine total_mapIdx _ _ _ _ fun i rs => total_mapIdx _ _ _ _ fun r ps => ?_
  rw [Census.total_map]
  refine Census.total_le _ _ _ fun p _ => ?_
  simp only [Function.comp_def, Census.total_map]
  refine Census.total_le _ _ _ fun b _ => Census.total_le _ _ _ fun cb _ => ?_
  split
  · exact zero cb
  · exact Nat.le_refl _

private theorem blank_mem {data : ByteArray} {g : Layout} {x : TileCodeBlocks} {ps row p}
    (hps : ps ∈ (blank data g x).comps) (hrow : row ∈ ps) (hp : p ∈ row) :
    ∃ ps' ∈ x.comps, ∃ row' ∈ ps', ∃ p' ∈ row', p.bands.size = p'.bands.size := by
  unfold blank at hps
  obtain ⟨i, hi, rfl⟩ := Array.mem_mapIdx.mp hps
  obtain ⟨r, hr, rfl⟩ := Array.mem_mapIdx.mp hrow
  obtain ⟨p', hp', rfl⟩ := Array.mem_map.mp hp
  exact ⟨_, Array.getElem_mem hi, _, Array.getElem_mem hr, p', hp', by simp⟩

/-- The code-blocks read at a visit and those given to reconstruction keep within the counts of the
packet log. -/
theorem given_counts {L : Limits} {h : Header} {data : ByteArray} {idx : Array (Array Nat)}
    (facts : HeaderFacts L data h) {v : TileVisit} (bounds : VisitBounds L h data idx v) (g : Layout)
    (red : Nat) :
    (Image.visitCounts L v).Holds (given data g red v.tile (kept L h data idx v)) := by
  cases store : kept L h data idx v with
  | none =>
    exact ⟨fun _ e => (nomatch e), fun _ e => (nomatch e), Nat.zero_le _, Nat.zero_le _,
      Nat.zero_le _, Nat.zero_le _⟩
  | some x =>
    obtain ⟨tp, mem, hs, _, part, passes⟩ := bounds.store x store
    obtain ⟨p, b, n, s, r⟩ := Census.tile_census_of (facts.storage tp mem).1 part
    rw [passes] at n s r
    have few : ∀ ps ∈ x.comps, ∀ row ∈ ps, ∀ q ∈ row, q.bands.size ≤ 3 := by
      intro ps hps row hrow q hq
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hps
      obtain ⟨r, hr, rfl⟩ := Array.mem_iff_getElem.mp hrow
      refine ((GeometryInit.reached_geometry part i r).2 q ?_).1
      simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi,
        Array.getElem?_eq_getElem hr] using hq
    unfold given
    dsimp only
    split
    · exact ⟨fun _ e => by cases e; exact p, fun _ e => by cases e; exact few, b, n, s, r⟩
    · refine ⟨fun _ e => ?_, fun _ e => ?_, ?_, ?_, ?_, ?_⟩
      · cases e
        refine Nat.le_trans ?_ p
        unfold blank Census.precinctSum
        refine total_mapIdx _ _ _ _ fun i rs => total_mapIdx _ _ _ _ fun r ps => ?_
        rw [Census.total_map]
        exact Nat.le_refl _
      · cases e
        intro ps hps row hrow q hq
        obtain ⟨ps', h1, row', h2, q', h3, same⟩ := blank_mem hps hrow hq
        rw [same]
        exact few ps' h1 row' h2 q' h3
      · exact Nat.le_trans (blank_store data g x _ fun _ => Nat.le_refl _) b
      · exact Nat.le_trans (blank_store data g x _ fun _ => Nat.zero_le _) n
      · exact Nat.le_trans (blank_store data g x _ fun _ => Nat.zero_le _) s
      · exact Nat.le_trans (blank_store data g x _ fun _ => Nat.zero_le _) r

/-- No code-block given to reconstruction has more than `maxPassesPerCodeBlock` passes. -/
theorem given_blockPasses {L : Limits} {data : ByteArray} {g : Layout} {red t : Nat}
    {a : Option TileCodeBlocks}
    (all : ∀ x, a = some x → ∀ b ∈ x.blocks, b.block.numPasses ≤ L.maxPassesPerCodeBlock) :
    ∀ x, given data g red t a = some x → ∀ b ∈ x.blocks, b.block.numPasses ≤ L.maxPassesPerCodeBlock := by
  cases a with
  | none => intro _ e; cases e
  | some x =>
    have old := all x rfl
    intro y e
    unfold given at e
    dsimp only at e
    split at e
    · cases e; exact old
    · cases e
      have inside : ∀ ps ∈ x.comps, ∀ row ∈ ps, ∀ p ∈ row, ∀ b ∈ p.bands, ∀ cb ∈ b.blocks,
          cb.numPasses ≤ L.maxPassesPerCodeBlock := by
        intro ps hps row hrow p hp b hb cb hcb
        obtain ⟨i, hi⟩ := List.getElem?_of_mem (Array.mem_toList_iff.mpr hps)
        obtain ⟨r, hr⟩ := List.getElem?_of_mem (Array.mem_toList_iff.mpr hrow)
        obtain ⟨k, hk⟩ := List.getElem?_of_mem (Array.mem_toList_iff.mpr hb)
        refine old ⟨i, r, p.index, k, b, cb⟩ ?_
        simp only [TileCodeBlocks.blocks, List.mem_flatMap, List.mem_map]
        exact ⟨(ps, i), List.mem_zipIdx_iff_getElem?.2 hi, (row, r), List.mem_zipIdx_iff_getElem?.2 hr,
          p, Array.mem_toList_iff.mpr hp, (b, k), List.mem_zipIdx_iff_getElem?.2 hk,
          cb, Array.mem_toList_iff.mpr hcb, rfl⟩
      intro b hb
      simp only [TileCodeBlocks.blocks, List.mem_flatMap, List.mem_map, Array.mem_toList_iff] at hb
      obtain ⟨⟨rs, i⟩, hi, ⟨ps, r⟩, hr, p, hp, ⟨bo, bi⟩, hbo, cb, hcb, rfl⟩ := hb
      have hi := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hi)
      have hr := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hr)
      have hbo := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hbo)
      rw [Array.mem_toList_iff] at hi hr hbo
      unfold blank at hi
      obtain ⟨i', hi', rfl⟩ := Array.mem_mapIdx.mp hi
      obtain ⟨r', hr', rfl⟩ := Array.mem_mapIdx.mp hr
      obtain ⟨p', hp', rfl⟩ := Array.mem_map.mp hp
      obtain ⟨b', hb', rfl⟩ := Array.mem_map.mp hbo
      obtain ⟨c', hc', rfl⟩ := Array.mem_map.mp hcb
      dsimp only
      split
      · exact Nat.zero_le _
      · exact inside _ (Array.getElem_mem hi') _ (Array.getElem_mem hr') p' hp' b' hb' c' hc'

/-! ## Stages -/

/-- The metered stages of the lenient decoder. -/
inductive Stage where
  /-- Packed packet headers of the visited tiles. **Reference price.** -/
  | select
  /-- Tile, resolution, precinct and code-block geometry. **Reference price.** -/
  | geometry
  /-- Packet index, packet budget and packet iteration. -/
  | progression
  /-- Packet headers and bodies. **Reference price.** -/
  | packets
  /-- Gathering of tile-part data and translation of the byte ranges. **Reference price.** -/
  | store
  /-- One step of the tile-components. -/
  | component (s : Component.Stage)
  deriving DecidableEq, Repr

/-- All stages. -/
def Stage.all : List Stage :=
  [.select, .geometry, .progression, .packets, .store] ++ Component.Stage.all.map .component

/-- Every stage is in the list. -/
theorem Stage.mem_all (s : Stage) : s ∈ Stage.all := by
  cases s with
  | component s => cases s <;> decide
  | _ => decide

/-- The packet loop ends in a reached state, whether it finished or stopped. -/
theorem loop_reached {L : Limits} {h : Header} {data : ByteArray} {tp : TileParams}
    {hs : Option HeaderStream} {pb : Nat} {g : Layout} {c : Coding} {precs base spans buf parts}
    (facts : HeaderFacts L data h) (layout : Layout.ofHeader h tp.index = .ok (g, c))
    (quota : L.check JPEG2000.Tier2.Packet.loc .packets (iterationWork g c.progression c.poc) = .ok ())
    (init : initPrecincts L g = .ok (precs, base, spans)) (input : tileData data tp.tile = .ok (buf, parts)) :
    match forPackets g c.progression c.poc (Lenient.packetStep L c base (hs.map (·.bytes)).isNone pb)
      (firstState precs buf hs) with
    | .ok s => Reached L h data tp hs pb g c precs base spans buf parts s
    | .error (_, s) => Reached L h data tp hs pb g c precs base spans buf parts s := by
  have fold : forPackets g c.progression c.poc
      (Lenient.packetStep L c base (hs.map (·.bytes)).isNone pb) (firstState precs buf hs) =
      (schedule g [] (volumes g c.progression c.poc)).foldlM
        (visitPacket L c base (hs.map (·.bytes)).isNone pb) (firstState precs buf hs) :=
    forPackets_fold g (facts.wf layout) _ _ _ _
  have log := loop_log L c base (hs.map (·.bytes)).isNone pb
    (schedule g [] (volumes g c.progression c.poc)) (firstState precs buf hs)
  rw [fold]
  dsimp only at log
  split at log
  · rename_i eq
    rw [eq]
    exact ⟨layout, quota, init, input, _, List.prefix_refl _, log.2.1⟩
  · rename_i eq
    rw [eq]
    exact ⟨layout, quota, init, input, log.2.1⟩

/-- `Image.storeTile` for a packet loop that can stop: the packets read before a bad one are
translated too. -/
def storeTile (L : Limits) (h : Header) (data : ByteArray) (tp : TileParams)
    (hs : Option HeaderStream) (pb : Nat) : Nat :=
  match Layout.ofHeader h tp.index with
  | .error _ => 0
  | .ok (g, c) =>
    match L.check JPEG2000.Tier2.Packet.loc .packets (iterationWork g c.progression c.poc) with
    | .error _ => 0
    | .ok _ => match initPrecincts L g with
      | .error _ => 0
      | .ok (precs, base, spans) =>
        (2 + 4 * tp.tile.parts.size + (HeaderWork.chargedTile data tp.tile.parts.toList (ByteArray.empty, #[])).2) +
        match tileData data tp.tile with
        | .error _ => 0
        | .ok (buf, parts) =>
          match forPackets g c.progression c.poc
            (Lenient.packetStep L c base (hs.map (·.bytes)).isNone pb) (firstState precs buf hs) with
          | .error (_, s) => SegmentHistory.translationCharge s parts spans
          | .ok s => SegmentHistory.translationCharge s parts spans

private theorem storeTile_le {L : Limits} {h : Header} {data : ByteArray} {tp : TileParams}
    (facts : HeaderFacts L data h) (member : tp ∈ h.tiles) (hs : Option HeaderStream) (pb : Nat) :
    storeTile L h data tp hs pb ≤ NativeCost.gatherLimit L data.size + SegmentHistory.translationBudget L := by
  unfold storeTile
  split
  · exact Nat.zero_le _
  rename_i g c layout
  split
  · exact Nat.zero_le _
  rename_i u quota
  cases u
  split
  · exact Nat.zero_le _
  rename_i precs base spans init
  have k := (facts.storage tp member).1
  have copies := (HeaderWork.tileData_copy_charge data tp.tile).2.1
  have cap := Nat.mul_le_mul k (Nat.add_le_add_left (Nat.mul_le_mul_right data.size k) data.size)
  refine Nat.add_le_add (by unfold NativeCost.gatherLimit; omega) ?_
  split
  · exact Nat.zero_le _
  rename_i buf parts input
  have reached := loop_reached (hs := hs) (pb := pb) facts layout quota init input
  split at reached
  · rename_i eq
    rw [eq]
    exact SegmentHistory.reached_translation facts member reached
  · rename_i eq
    rw [eq]
    exact SegmentHistory.reached_translation facts member reached

/-- One stage of one visited tile. -/
def visitSpend {L : Limits} {h : Header} {data : ByteArray} (facts : HeaderFacts L data h)
    (idx : Array (Array Nat)) (red : Nat) (v : TileVisit) : Stage → Nat
  | .select => 8 * match hit : h.tiles[v.cursor]? with
    | none => 0
    | some _ => (HeaderPayload.selectPayloadOf facts (Array.mem_of_getElem? hit)
        (idx.getD v.cursor #[])).run.2
  | .geometry => GeometryInit.aheadWorkOf facts v.tile
  | .progression => Image.present h data idx v fun tp hs =>
      Image.progressionTile L h data tp hs v.passesBefore
  | .packets => Image.packetVisit L data h idx v
  | .store => 1 + Image.present h data idx v fun tp hs => storeTile L h data tp hs v.passesBefore
  | .component s => match Layout.ofHeader h v.tile with
    | .error _ => 0
    | .ok (g, c) => if Resources.tileCells g red ≤ L.maxWorkSamples then
        Component.tileSpend L h data g c (given data g red v.tile (kept L h data idx v)) red s else 0

/-- **What a stage costs on an input**, over all tiles that the lenient decoder reads. -/
def spend (L : Limits) (data : ByteArray) (red : Nat) (s : Stage) : Nat :=
  match entry : prepare L data red with
  | .error _ => 0
  | .ok (_, idx, _) =>
    ((visits L data red).map fun v => visitSpend (prepare_facts entry) idx red v s).sum

/-- **The bound of a stage** from the limits and the number `n` of input bytes. From `progression` on
it is the bound of the strict decoder. -/
def limit (L : Limits) (n : Nat) : Stage → Nat
  | .select => L.maxTiles * (8 * HeaderPayload.selectionBudget L n)
  | .geometry => L.maxTiles * GeometryInit.perTile L
  | .progression => Image.limit L n .progression
  | .packets => Image.limit L n .packets
  | .store => Image.limit L n .store
  | .component s => Image.limit L n (.component s)

private theorem sum_visits (vs : List TileVisit) (f : TileVisit → Nat) (cap k : Nat)
    (le : ∀ v ∈ vs, f v ≤ cap + k * passSum v.packets) :
    (vs.map f).sum ≤ vs.length * cap + k * imagePasses vs := by
  induction vs with
  | nil => exact Nat.zero_le _
  | cons v vs ih =>
    have a := le v (by simp)
    have b := ih fun w hw => le w (by simp [hw])
    simp only [List.map_cons, List.sum_cons, List.length_cons, imagePasses, Nat.succ_mul, Nat.mul_add] at b ⊢
    omega

private theorem packets_le {L : Limits} {h : Header} {data : ByteArray} {idx : Array (Array Nat)}
    {v : TileVisit} (facts : HeaderFacts L data h) (bounds : VisitBounds L h data idx v) :
    Image.packetVisit L data h idx v ≤
      NativeCost.bodyLimit L + L.maxPackets * PacketLocalWork.attemptBudget L := by
  have prior : v.passesBefore ≤ L.maxCodingPasses := by have := bounds.passes; omega
  have cost : charge (v.packets.map Prod.fst) ≤ L.maxPackets := by
    have := bounds.cost
    cases hv : v.present <;> simp [hv] at this <;> omega
  exact Nat.add_le_add (Image.present_le fun tp _ hs => NativeCost.body_le_of facts tp hs _ prior)
    (Nat.mul_le_mul_right _ (Nat.le_trans bounds.calls (Nat.le_trans bounds.positions cost)))

private theorem component_le {L : Limits} {h : Header} {data : ByteArray} {idx : Array (Array Nat)}
    {v : TileVisit} (facts : HeaderFacts L data h) (bounds : VisitBounds L h data idx v) (red : Nat)
    (s : Component.Stage) : visitSpend facts idx red v (.component s) ≤
      Image.tileShare L data.size s + Image.passShare L data.size s * passSum v.packets := by
  simp only [visitSpend]
  split
  · exact Nat.zero_le _
  rename_i g c layout
  split
  · rename_i ok
    exact Nat.le_trans (Component.tile_work_of facts layout (given_counts facts bounds g red) ok s)
      (Image.limit_split L data.size _ _ _ (facts.layout_budget layout).1 ok s)
  · exact Nat.zero_le _

/-- **Each metered stage of `decodeCodestreamLenient`** is within its bound, on every input: decodes
that fail are included, and so are the tiles that the parallel window reads ahead. -/
theorem stage_work (L : Limits) (data : ByteArray) (red : Nat) (s : Stage) :
    spend L data red s ≤ limit L data.size s := by
  unfold spend
  split
  · exact Nat.zero_le _
  rename_i h idx initial entry
  have facts := prepare_facts entry
  obtain ⟨tiles, passes, each⟩ := visits_bounds entry
  have flat (f : TileVisit → Nat) (cap : Nat) (le : ∀ v ∈ visits L data red, f v ≤ cap) :
      ((visits L data red).map f).sum ≤ L.maxTiles * cap := by
    refine Nat.le_trans (sum_visits _ f cap 0 fun v hv => Nat.le_trans (le v hv) (Nat.le_add_right ..)) ?_
    rw [Nat.zero_mul]
    exact Nat.mul_le_mul_right _ tiles
  cases s with
  | select =>
    refine flat _ _ fun v _ => Nat.mul_le_mul_left 8 ?_
    split
    · exact Nat.zero_le _
    · exact (HeaderPayload.selectPayloadOf ..).bound
  | geometry => exact flat _ _ fun v _ => GeometryInit.aheadWorkOf_le _ v.tile
  | progression =>
    exact flat _ _ fun v _ => Image.present_le fun tp _ hs => Image.progressionTile_le_of facts tp hs _
  | packets => exact flat _ _ fun v hv => packets_le facts (each v hv)
  | store =>
    exact flat _ _ fun v _ => Nat.add_le_add_left
      (Image.present_le fun tp member hs => storeTile_le facts member hs _) 1
  | component s =>
    refine Nat.le_trans (sum_visits _ _ _ _ fun v hv => component_le facts (each v hv) red s) ?_
    exact Nat.add_le_add (Nat.mul_le_mul_right _ tiles) (Nat.mul_le_mul_left _ passes)

/-- Work of the metered stages. -/
def work (L : Limits) (data : ByteArray) (red : Nat) : Nat := (Stage.all.map (spend L data red)).sum

/-- Bound of `work`. -/
def budget (L : Limits) (n : Nat) : Nat := (Stage.all.map (limit L n)).sum

/-- **S3 for the metered stages of the lenient decoder**, on every input. `decodeLenient` with the
options `opts` costs the same in these stages, at `red = opts.reduce`. This is not a total of the
decoder: the module doc lists the parts without a meter. -/
theorem stages_total (L : Limits) (data : ByteArray) (red : Nat) :
    work L data red ≤ budget L data.size := by
  unfold work budget
  induction Stage.all with
  | nil => exact Nat.le_refl _
  | cons s ss ih => exact Nat.add_le_add (stage_work L data red s) ih

/-- **Tier-1 of a lenient decode, on every input.** The code-blocks given to reconstruction, summed
over all tiles that are read, hold at most `maxCodingPasses` coding passes and as many segments, at
most `maxCodeBlocks` blocks per tile, and at most `maxPassesPerCodeBlock` passes in each block. -/
theorem codestream_tier1 {L : Limits} {data : ByteArray} {red : Nat} {h : Header}
    {idx : Array (Array Nat)} {initial} (ok : prepare L data red = .ok (h, idx, initial))
    (layouts : Nat → Layout) :
    let store := fun (v : TileVisit) => given data (layouts v.tile) red v.tile (kept L h data idx v)
    ((visits L data red).map fun v => Census.tileSum Census.passCount (store v)).sum ≤
        L.maxCodingPasses ∧
      ((visits L data red).map fun v => Census.tileSum (·.segments.size) (store v)).sum ≤
        L.maxCodingPasses ∧
      ∀ v ∈ visits L data red, Census.tileSum (fun _ => 1) (store v) ≤ L.maxCodeBlocks ∧
        ∀ x, store v = some x → ∀ b ∈ x.blocks, b.block.numPasses ≤ L.maxPassesPerCodeBlock := by
  have facts := prepare_facts ok
  obtain ⟨_, passes, each⟩ := visits_bounds ok
  dsimp only
  have sum (f : TileVisit → Nat) (le : ∀ v ∈ visits L data red, f v ≤ passSum v.packets) :
      ((visits L data red).map f).sum ≤ L.maxCodingPasses := by
    have := sum_visits (visits L data red) f 0 1 fun v hv => by have := le v hv; omega
    omega
  refine ⟨sum _ fun v hv => (given_counts facts (each v hv) _ red).passes,
    sum _ fun v hv => (given_counts facts (each v hv) _ red).segments,
    fun v hv => ⟨(given_counts facts (each v hv) _ red).blocks, given_blockPasses fun x hx => ?_⟩⟩
  obtain ⟨_, _, _, _, store, _⟩ := (each v hv).store x hx
  exact partial_blockPasses store

end JPEG2000.Spec.Lenient
