import Spec.Resources.ProgressionFields

/-!
# Every progression volume has a layer (Plan.md §4 S3; T.800 A.6.1, A.6.6, B.12.2)

The marker readers refuse a `COD` with no layers and a `POC` entry with `LYEpoc = 0`. Here that
fact is carried through the header parser to the volumes of a tile. The bounds on the compiled
packet progression need it: a volume without layers would emit no packet, so nothing checked
against `Limits.maxPackets` would pay for listing and sorting its precincts.
-/

namespace JPEG2000.Spec.Resources.Compiled.PacketIndex

open JPEG2000 JPEG2000.Bytes JPEG2000.Marker JPEG2000.TilePart JPEG2000.Header JPEG2000.Progression
open Tier2Equiv (bind_ok)

private def Entries (xs : Array PocEntry) : Prop := ∀ e ∈ xs, e.layerEnd ≠ 0

private theorem entry_layer {n : Nat} {r r' : Reader} {e : PocEntry}
    (ok : readPocEntry n r = .ok (e, r')) : e.layerEnd ≠ 0 := by
  unfold readPocEntry at ok
  iterate 5 obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨⟨_, _⟩, _, ok⟩ := bind_ok ok
  dsimp only at ok
  split at ok <;> try contradiction
  simp only [pure_bind] at ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨_, layer, ok⟩ := bind_ok ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  cases ok
  unfold Marker.require at layer
  split at layer
  · rename_i ne; exact of_decide_eq_true ne
  · cases layer

private theorem poc_layers {L : Limits} {n : Nat} {r : Reader} {p : POC}
    (ok : parsePOC L n r = .ok p) : Entries p.entries := by
  unfold parsePOC at ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨_, read, ok⟩ := bind_ok ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  cases ok
  exact HeaderWF.readArray_inv (fun e : PocEntry => e.layerEnd ≠ 0) _ (fun _ _ _ => entry_layer)
    _ _ _ _ _ (by simp) read

private theorem cod_layers {L : Limits} {d : COD} (hd : HeaderWF.SegmentRead L (.cod d)) :
    1 ≤ d.layers.toNat := by
  obtain ⟨_, h⟩ := hd
  unfold parseCOD at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok h
  dsimp only at h
  split at h <;> try contradiction
  simp only [pure_bind] at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok h
  obtain ⟨_, layer, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok h
  split at h <;> try contradiction
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  cases h
  unfold Marker.require at layer
  split at layer
  · rename_i ne
    exact Nat.pos_of_ne_zero fun z => of_decide_eq_true ne (UInt16.toNat_inj.1 z)
  · cases layer

/-! ## Main header -/

private def Main (a : Acc) : Prop := ∀ p ∈ a.poc, Entries p.entries

private theorem main_step {L : Limits} {a z : Acc} {c m b} (ha : Main a)
    (ok : addSegment L c a m b = .ok z) : Main z := by
  unfold addSegment at ok
  generalize (m == Code.COD) = k0 at ok
  generalize (m == Code.COC) = k1 at ok
  generalize (m == Code.QCD) = k2 at ok
  generalize (m == Code.QCC) = k3 at ok
  generalize (m == Code.RGN) = k4 at ok
  generalize (m == Code.POC) = k5 at ok
  generalize (m == Code.COM) = k6 at ok
  generalize (m == Code.CRG) = k7 at ok
  generalize (m == Code.CAP) = k8 at ok
  generalize (m == Code.TLM || m == Code.PLM || m == Code.PPM) = k9 at ok
  cases k0 <;> simp only [Bool.false_eq_true, ↓reduceIte] at ok
  case true =>
    repeat' obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok
    exact ha
  cases k1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at ok
  case true =>
    repeat' obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok
    exact ha
  cases k2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at ok
  case true =>
    repeat' obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok
    exact ha
  cases k3 <;> simp only [Bool.false_eq_true, ↓reduceIte] at ok
  case true =>
    repeat' obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok
    exact ha
  cases k4 <;> simp only [Bool.false_eq_true, ↓reduceIte] at ok
  case true =>
    repeat' obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok
    exact ha
  cases k5 <;> simp only [Bool.false_eq_true, ↓reduceIte] at ok
  case true =>
    repeat' obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok
    intro p hp
    rcases Array.mem_push.1 hp with h | rfl
    · exact ha p h
    · exact poc_layers (by assumption)
  cases k6 <;> simp only [Bool.false_eq_true, ↓reduceIte] at ok
  case true =>
    repeat' obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok
    exact ha
  cases k7 <;> simp only [Bool.false_eq_true, ↓reduceIte] at ok
  case true =>
    repeat' obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok
    exact ha
  cases k8 <;> simp only [Bool.false_eq_true, ↓reduceIte] at ok
  case true =>
    repeat' obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok
    exact ha
  cases k9 <;> simp only [Bool.false_eq_true, ↓reduceIte] at ok
  case true =>
    repeat' obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok
    exact ha
  cases ok; exact ha

private theorem main_loop {L : Limits} {a z : Acc} {c f r t} (ha : Main a)
    (ok : segmentLoop L c f a r = .ok (z, t)) : Main z := by
  induction f generalizing a r with
  | zero => cases ok
  | succ f ih =>
    simp only [segmentLoop] at ok
    repeat' split at ok <;> try contradiction
    all_goals first
      | (cases ok; exact ha)
      | (apply ih _ ok; first | exact ha | (apply main_step _ (by assumption); exact ha))

private theorem main_layers {L : Limits} {r t : Reader} {mh : MainHeader}
    (ok : parseMainHeader L r = .ok (mh, t)) : ∀ p ∈ mh.poc, Entries p.entries := by
  unfold parseMainHeader at ok
  iterate 6 obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨⟨a, t'⟩, loop, ok⟩ := bind_ok ok
  cases hc : a.cod <;> simp only [hc] at ok <;> try contradiction
  cases hq : a.qcd <;> simp only [hq] at ok <;> try contradiction
  cases ok
  exact main_loop (by intro p hp; simp at hp) loop

/-! ## Tile-part headers -/

private def Seg : TileSegment → Prop
  | .poc p => Entries p.entries
  | _ => True

private def Part (p : TilePartHeader) : Prop := ∀ s ∈ p.segments, Seg s

private theorem tp_step {L : Limits} {a z : TPAcc} {c first ppm m b} (ha : ∀ s ∈ a.segments, Seg s)
    (ok : addTileSegment L c first ppm a m b = .ok z) : ∀ s ∈ z.segments, Seg s := by
  unfold addTileSegment at ok
  repeat' first | (split at ok <;> try contradiction) | (obtain ⟨_, _, ok⟩ := bind_ok ok)
  all_goals cases ok
  all_goals first
    | exact ha
    | (intro s hs
       rcases Array.mem_push.1 hs with h | rfl
       · exact ha s h
       · first | trivial | exact poc_layers (by assumption))

private theorem tp_loop {L : Limits} {a z : TPAcc} {c first ppm f r t}
    (ha : ∀ s ∈ a.segments, Seg s)
    (ok : headerLoop L c first ppm f a r = .ok (z, t)) : ∀ s ∈ z.segments, Seg s := by
  induction f generalizing a r with
  | zero => cases ok
  | succ f ih =>
    simp only [headerLoop] at ok
    repeat' split at ok <;> try contradiction
    all_goals first
      | (cases ok; exact ha)
      | (apply ih _ ok; first | exact ha | (apply tp_step _ (by assumption); exact ha))

private def Good (s : State) : Prop := ∀ ps ∈ s.parts, ∀ p ∈ ps, Part p

private theorem part_step {c : Ctx} {s z : State} {r t} (hs : Good s)
    (ok : readTilePart c s r = .ok (z, t)) : Good z := by
  unfold readTilePart at ok
  iterate 9 obtain ⟨_, _, ok⟩ := bind_ok ok
  dsimp only at ok
  split at ok <;> split at ok <;> try contradiction
  all_goals
    simp only [pure_bind] at ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    obtain ⟨⟨a, b⟩, loop, ok⟩ := bind_ok ok
    cases ok
    have new := tp_loop (by intro s h; simp at h) loop
    intro ps hp
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hp
    have prev := hs _ (Array.getElem_mem (xs := s.parts) (i := j) (by simpa using hj))
    simp only [Array.getElem_modify]
    split
    · intro p hp
      rcases Array.mem_push.1 hp with h | rfl
      · exact prev p h
      · exact new
    · exact prev

private theorem part_loop {c : Ctx} {s z : State} {r f} (hs : Good s)
    (ok : tilePartLoop c f s r = .ok z) : Good z := by
  induction f generalizing s r with
  | zero => cases ok
  | succ f ih =>
    simp only [tilePartLoop] at ok
    repeat' split at ok <;> try contradiction
    all_goals first | (cases ok; exact hs) | exact ih (part_step hs (by assumption)) ok

private theorem assembled {L : Limits} {n i packets parts} {acc out : Array Tile} {corr}
    (each : ∀ ps ∈ parts, ∀ p ∈ ps, Part p) (ha : ∀ t ∈ acc, ∀ p ∈ t.parts, Part p)
    (ok : assembleTiles L corr parts n i packets acc = .ok out) :
    ∀ t ∈ out, ∀ p ∈ t.parts, Part p := by
  induction n generalizing i packets acc with
  | zero => cases ok; exact ha
  | succ n ih =>
    simp only [assembleTiles] at ok
    split at ok
    · exact ih ha ok
    split at ok <;> try contradiction
    rename_i tile ht
    split at ok <;> try contradiction
    apply ih _ ok
    intro t hm
    rcases Array.mem_push.mp hm with h | rfl
    · exact ha _ h
    · have hp : t.parts = parts[i]?.getD #[] := by
        unfold assembleTile at ht
        dsimp only at ht
        split at ht <;> split at ht <;> try contradiction
        all_goals repeat' obtain ⟨_, _, ht⟩ := bind_ok ht
        all_goals cases ht; rfl
      rw [hp]
      cases get : parts[i]? with
      | none => intro p hp; simp at hp
      | some p => exact each _ (Array.mem_of_getElem? get)

private theorem tile_layers {L : Limits} {mh : MainHeader} {r ts}
    (ok : parseTileParts L mh r = .ok ts) : ∀ t ∈ ts, ∀ p ∈ t.parts, Part p := by
  unfold parseTileParts at ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨s, loop, ok⟩ := bind_ok ok
  refine assembled (part_loop ?_ loop) (by simp) ok
  intro ps h
  simp only [Array.mem_replicate] at h
  obtain ⟨_, rfl⟩ := h
  intro p hp; simp at hp

private theorem segs_layers {t : Tile} (ht : ∀ p ∈ t.parts, Part p) : Entries (tileSegs t).poc := by
  unfold tileSegs
  rw [← Array.foldl_toList]
  let P := fun (s : TileSegs) => Entries s.poc
  refine HeaderWF.list_foldl_inv P _ _ ?_ _ (by intro e h; simp at h)
  intro p hp acc ha
  rw [← Array.foldl_toList]
  refine HeaderWF.list_foldl_inv P _ _ ?_ _ ha
  intro s hs acc ha
  have read := ht p (Array.mem_def.2 hp) s (Array.mem_def.2 hs)
  cases s <;> first
    | exact ha
    | (intro e he
       rcases Array.mem_append.1 he with h | h
       · exact ha e h
       · exact read e h)

/-! ## Merged codings -/

/-- Every POC entry that a tile-part header reads has a layer. -/
def PartLayers (p : TilePartHeader) : Prop := Part p

/-- The header loop of a tile-part gives `PartLayers`. -/
theorem header_layers {L : Limits} {a z : TPAcc} {c first ppm f r t} (fresh : a.segments = #[])
    (ok : headerLoop L c first ppm f a r = .ok (z, t)) (p : TilePartHeader)
    (same : p.segments = z.segments) : PartLayers p := by
  unfold PartLayers Part
  rw [same]
  exact tp_loop (by rw [fresh]; intro s h; simp at h) ok

/-- Dropping packet lengths keeps `PartLayers`. -/
theorem PartLayers.trim {p : TilePartHeader} (h : PartLayers p) (o : Bool) : PartLayers (p.trim o) := by
  cases o
  · exact h
  intro s hs
  obtain ⟨u, hu, rfl⟩ := Array.mem_map.1 hs
  have := h u hu
  cases u <;> exact this

/-- A coding with at least one layer in its default and in every POC entry. -/
def Layered (c : Coding) : Prop := 1 ≤ c.layers ∧ ∀ e ∈ c.poc, e.layerEnd ≠ 0

/-- The coding of the main header is `Layered`. -/
theorem main_layered {L : Limits} {r t : Reader} {mh : MainHeader} {d : Coding}
    (hm : parseMainHeader L r = .ok (mh, t)) (md : mainCoding mh = .ok d) : Layered d := by
  have main := main_layers hm
  have mainLayers := cod_layers ((HeaderWF.parseMainHeader_fields hm).2.cod _ rfl)
  unfold mainCoding at md
  repeat' obtain ⟨_, _, md⟩ := bind_ok md
  cases md
  refine ⟨mainLayers, ?_⟩
  dsimp only
  rw [← Array.foldl_toList]
  refine HeaderWF.list_foldl_inv Entries _ _ ?_ _ (by intro e h; simp at h)
  intro p hp acc ha e he
  rcases Array.mem_append.1 he with h | h
  · exact ha e h
  · exact main p (Array.mem_def.2 hp) e h

/-- The merged coding of a tile is `Layered`, given where its segments come from. -/
theorem tile_layered {L : Limits} {r t : Reader} {mh : MainHeader} {ov : Overrides} {d c : Coding}
    {tl : Tile} (hm : parseMainHeader L r = .ok (mh, t)) (hd : Layered d)
    (source : ∀ p ∈ tl.parts, ∀ s ∈ p.segments, HeaderWF.SegmentRead L s)
    (parts : ∀ p ∈ tl.parts, PartLayers p) (hc : tileCoding mh ov d tl = .ok c) : Layered c := by
  have mainLayers := cod_layers ((HeaderWF.parseMainHeader_fields hm).2.cod _ rfl)
  have pc := segs_layers parts
  have layers : 1 ≤ ((tileSegs tl).cod.getD mh.cod).layers.toNat := by
    unfold tileSegs
    rw [← Array.foldl_toList]
    let P := fun (s : TileSegs) => 1 ≤ (s.cod.getD mh.cod).layers.toNat
    refine HeaderWF.list_foldl_inv P _ _ ?_ _ mainLayers
    intro p hp acc ha
    rw [← Array.foldl_toList]
    refine HeaderWF.list_foldl_inv P _ _ ?_ _ ha
    intro s hs acc ha
    have read := source p (Array.mem_def.2 hp) s (Array.mem_def.2 hs)
    cases s <;> first | exact ha | exact cod_layers read
  have selected : Entries (if (tileSegs tl).poc.isEmpty then d.poc else (tileSegs tl).poc) := by
    split <;> first | exact hd.2 | exact pc
  unfold tileCoding at hc
  dsimp only at hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  split at hc
  · obtain ⟨_, r, hc⟩ := bind_ok hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    cases hc; cases r; exact ⟨layers, selected⟩
  · obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, r, hc⟩ := bind_ok hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    cases hc; cases r; exact ⟨layers, selected⟩

private theorem codings {L : Limits} {data : ByteArray} {h : Header}
    (ok : Header.parse L data = .ok h) : Layered h.defaults ∧ ∀ tp ∈ h.tiles, Layered tp.coding := by
  unfold Header.parse at ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  unfold parseCodestreamIn at ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨⟨mh, _⟩, hm, ok⟩ := bind_ok ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨d, md, ok⟩ := bind_ok ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨tiles, tileReads, ok⟩ := bind_ok ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨tps, hmap, ok⟩ := bind_ok ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  cases ok
  have hd := main_layered hm md
  refine ⟨hd, Tier2WF.arrayMapM_mem _ _ _ ?_ _ hmap⟩
  intro t mem tp ht
  obtain ⟨c, hc, ht⟩ := bind_ok ht
  cases ht
  exact tile_layered hm hd (HeaderWF.parseTileParts_fields tileReads t mem)
    (tile_layers tileReads t mem) hc

/-- The coding selected for a tile gives each of its volumes a layer, for any header. -/
theorem layout_layers {h : Header} {t g c} (defaults : Layered h.defaults)
    (tiles : ∀ tp ∈ h.tiles, Layered tp.coding) (layout : Layout.ofHeader h t = .ok (g, c)) :
    ∀ v ∈ volumes g c.progression c.poc, 1 ≤ v.le g := by
  have good : 1 ≤ g.layers ∧ Entries c.poc := by
    unfold Layout.ofHeader at layout
    dsimp only at layout
    split at layout <;> try contradiction
    obtain ⟨_, _, layout⟩ := bind_ok layout
    cases layout
    split
    · exact tiles _ (Array.mem_of_find?_eq_some (by assumption))
    · exact defaults
  intro v hv
  unfold volumes at hv
  split at hv
  · rw [List.mem_singleton.1 hv]
    exact Nat.le_min.2 ⟨good.1, good.1⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hv
    have ne := good.2 e (Array.mem_def.2 he)
    exact Nat.le_min.2 ⟨Nat.pos_of_ne_zero fun z => ne (UInt16.toNat_inj.1 z), good.1⟩

/-- **Every volume of a parsed tile has at least one layer**, whether it comes from `COD` or from
a `POC` entry of the main or a tile-part header. -/
theorem parsed_layers {L : Limits} {data : ByteArray} {h : Header} {t g c}
    (parsed : Header.parse L data = .ok h) (layout : Layout.ofHeader h t = .ok (g, c)) :
    ∀ v ∈ volumes g c.progression c.poc, 1 ≤ v.le g := by
  exact layout_layers (codings parsed).1 (codings parsed).2 layout

end JPEG2000.Spec.Resources.Compiled.PacketIndex
