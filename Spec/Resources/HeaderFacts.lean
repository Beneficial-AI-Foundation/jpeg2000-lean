import Spec.HeaderResolutions
import Spec.Resources.Compiled.ProgressionLayers

/-!
# The header facts that the resource meters use
(Plan.md §3 rule 3, §4 S3; T.800 A.4–A.7, B.2–B.6)

The step meters of `Spec/Resources` (packet traversal, packet bodies, Tier-1, reconstruction)
bound their work by the limits, because the header passed the checks of the parser. `HeaderFacts`
lists what they need of a header, without saying which parser made it. `HeaderFacts.of_parse` gives
the facts for the strict `Header.parse`; `Spec.Lenient.parseHeader_facts` gives them for the lenient
parser, whose headers can lack damaged tile-parts and tiles. A meter's general theorem ends in `_of`
and takes `HeaderFacts`; the theorem without the suffix is its instance at `Header.parse`.
-/

namespace JPEG2000.Spec.Resources

open JPEG2000 JPEG2000.Header JPEG2000.TilePart JPEG2000.Progression
open Tier2Equiv (bind_ok)

/-- Facts about a header, its limits and the input it was read from, on which all work bounds of
the later stages rest. -/
structure HeaderFacts (L : Limits) (data : ByteArray) (h : Header) : Prop where
  /-- Input size, image and tile grid, and the declared code-block, precinct and packet totals. -/
  within : HeaderWithin L data h
  /-- No component has a zero sub-sampling factor. -/
  sampling : ∀ c ∈ h.siz.components.toList, c.dx ≠ 0 ∧ c.dy ≠ 0
  /-- Number of components. -/
  components : h.siz.csiz ≤ L.maxComponents
  /-- Number of tiles with tile-parts. -/
  tiles : h.tiles.size ≤ L.maxTiles
  /-- Tile-parts of a tile, its packed packet headers, and the extent of its data. -/
  storage : ∀ tp ∈ h.tiles, tp.tile.parts.size ≤ L.maxTilePartsPerTile ∧
    tp.tile.ppt.size ≤ L.maxTilePartsPerTile * (data.size + 1) ∧
    ∀ p ∈ tp.tile.parts, p.data.stop ≤ data.size ∧ p.markers.size + p.segments.size ≤ data.size + 1
  /-- Descriptor tables of the packed packet headers of the main header. -/
  ppm : h.ppm.chunks.size ≤ L.maxTileParts ∧ h.ppm.segments.size ≤ data.size ∧
    (h.ppm.chunks.toList.map Array.size).sum ≤ L.maxTileParts * data.size
  /-- Decomposition levels, guard bits, ROI shift and exponents of every tile-component, and the
  order of the end points of its rectangle at every reduction. -/
  params : ∀ {t g c}, Layout.ofHeader h t = .ok (g, c) → ∀ (i : Fin g.numComps) (red : Nat),
    WideHeaderBounds.ComponentBounds L (g.comp i).params ∧
      let z := Assemble.reduceRect (g.comp i).rect red
      z.x0 ≤ z.x1 ∧ z.y0 ≤ z.y1
  /-- Layers of a tile and size of its progression table. -/
  progression : ∀ {t g c}, Layout.ofHeader h t = .ok (g, c) →
    g.layers ≤ L.maxLayers ∧ c.poc.size ≤ L.maxPocEntries
  /-- Every progression volume of a tile has a layer. -/
  layers : ∀ {t g c}, Layout.ofHeader h t = .ok (g, c) →
    ∀ v ∈ volumes g c.progression c.poc, 1 ≤ v.le g

private theorem map_geometry {α β : Type} (f : α → Except Error β)
    (xs : Array α) (ys : Array β) (ok : xs.mapM f = .ok ys) :
    ys.size = xs.size ∧ ∀ i (hi : i < xs.size) (ho : i < ys.size), f xs[i] = .ok ys[i] := by
  have aux (as : List α) (bs : List β) (h : as.mapM f = .ok bs) :
      bs.length = as.length ∧ ∀ i (ha : i < as.length) (hb : i < bs.length), f as[i] = .ok bs[i] := by
    induction as generalizing bs with
    | nil => cases h; simp
    | cons a as ih =>
      rw [List.mapM_cons] at h
      obtain ⟨b, first, h⟩ := bind_ok h
      obtain ⟨bs, rest, h⟩ := bind_ok h
      cases h
      obtain ⟨sz, idx⟩ := ih bs rest
      refine ⟨by simp [sz], ?_⟩
      intro i ha hb
      cases i with
      | zero => exact first
      | succ i => exact idx i (by simpa using ha) (by simpa using hb)
  rw [Array.mapM_eq_mapM_toList] at ok
  cases h : xs.toList.mapM f with
  | error => rw [h] at ok; contradiction
  | ok bs =>
    rw [h] at ok; cases ok
    obtain ⟨sz, idx⟩ := aux _ _ h
    refine ⟨by simpa using sz, ?_⟩
    intro i hi ho
    have e := idx i (by simpa using hi) (by simpa using ho)
    simpa using e

private theorem layout_components {h : Header} {tile : Nat} {g : Progression.Layout} {coding : Coding}
    (ok : Progression.Layout.ofHeader h tile = .ok (g, coding)) :
    g.numComps = h.siz.components.size ∧ ∀ i (_hi : i < g.numComps),
      JPEG2000.Tier2.Geometry.ofHeader h tile i = .ok (g.comp i) := by
  unfold Progression.Layout.ofHeader at ok
  dsimp only at ok
  split at ok <;> try contradiction
  obtain ⟨cs, hm, ok⟩ := bind_ok ok
  cases ok
  obtain ⟨sz, idx⟩ := map_geometry _ _ _ hm
  refine ⟨by simpa [Progression.Layout.numComps, Marker.SIZ.csiz] using sz, ?_⟩
  intro i hi
  change i < cs.size at hi
  have h := idx i (sz ▸ hi) hi
  simpa [Progression.Layout.comp, Array.getD_eq_getD_getElem?, hi] using h

private theorem cdiv_mono {a b : Nat} (le : a ≤ b) (d : Nat) : cdiv a d ≤ cdiv b d :=
  Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right le d) 1)

private theorem parsed_tiles {L : Limits} {data : ByteArray} {h : Header}
    (ok : Header.parse L data = .ok h) : h.tiles.size ≤ L.maxTiles := by
  unfold Header.parse at ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  unfold parseCodestreamIn at ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨⟨mh, _⟩, _, ok⟩ := bind_ok ok
  obtain ⟨_, hg, ok⟩ := bind_ok ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨⟨_, _⟩, _, ok⟩ := bind_ok ok
  obtain ⟨ts, ht, ok⟩ := bind_ok ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨tps, hm, ok⟩ := bind_ok ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  cases ok
  have same := HeaderWork.map_size hm
  have count := (HeaderResolutions.parseTileParts_indices ht).2.2
  have grid := ((checkGeometry_ok_iff L mh).1 hg).2.2.2.1
  dsimp only
  omega

/-- **The strict parser gives every fact.** -/
theorem HeaderFacts.of_parse {L : Limits} {data : ByteArray} {h : Header}
    (ok : Header.parse L data = .ok h) : HeaderFacts L data h where
  within := parse_within ok
  sampling := Equiv.parse_dxdy ok
  components := (HeaderWork.parse_storage ok).2.1
  tiles := parsed_tiles ok
  storage := HeaderWork.parse_tile_storage ok
  ppm := HeaderWork.parse_ppm ok
  params layout := WideHeaderBounds.parsed_component_bounds ok layout
  progression layout := ProgressionFields.parsed_limits ok layout
  layers layout := Compiled.PacketIndex.parsed_layers ok layout

namespace HeaderFacts

variable {L : Limits} {data : ByteArray} {h : Header} {t : Nat} {g : Layout} {c : Coding}

/-- Components and resolutions of a tile. -/
theorem layout_budget (facts : HeaderFacts L data h) (layout : Layout.ofHeader h t = .ok (g, c)) :
    g.numComps ≤ L.maxComponents ∧ ∀ i : Fin g.numComps,
      (g.comp i).numResolutions ≤ L.maxDecompLevels + 1 := by
  refine ⟨?_, fun i => Nat.add_le_add_right (facts.params layout i 0).1.levels 1⟩
  unfold Layout.ofHeader at layout
  dsimp only at layout
  split at layout <;> try contradiction
  obtain ⟨xs, hm, layout⟩ := bind_ok layout
  cases layout
  simpa [Layout.numComps, HeaderWork.map_size hm] using facts.components

/-- `Nmax` of a tile. -/
theorem levels (facts : HeaderFacts L data h) (layout : Layout.ofHeader h t = .ok (g, c)) :
    g.maxLevels ≤ L.maxDecompLevels := by
  have fold (xs : List Nat) (h : ∀ n ∈ xs, n ≤ L.maxDecompLevels) : xs.foldr max 0 ≤ L.maxDecompLevels := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons x xs ih => exact Nat.max_le.mpr ⟨h _ (by simp), ih (fun y hy => h y (by simp [hy]))⟩
  unfold Layout.maxLevels
  apply fold
  intro n mem
  obtain ⟨tc, htc, rfl⟩ := List.mem_map.mp mem
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp htc)
  have cap := (facts.params layout ⟨i, hi⟩ 0).1.levels
  simpa [Layout.comp, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi] using cap

/-- The packet iterator's order conditions hold for the layout. -/
theorem wf (facts : HeaderFacts L data h) (layout : Layout.ofHeader h t = .ok (g, c)) : g.WF :=
  Tier2Equiv.ofHeader_wf facts.sampling layout

/-- `NativePlacement.tile_grid` from the facts: the components of a tile are those of `SIZ`, and each
of their rectangles lies in the image, at every reduction. -/
theorem tile_grid (facts : HeaderFacts L data h) {tile red : Nat} {g : Progression.Layout}
    {coding : Coding}
    (ok : Progression.Layout.ofHeader h tile = .ok (g, coding)) :
    ∃ count : g.numComps = h.siz.components.size, ∀ i (hi : i < g.numComps),
      let d := JPEG2000.Decode.compImageRect h.siz (h.siz.components[i]'(count ▸ hi)) red
      let r := Assemble.reduceRect (g.comp i).rect red
      d.x0 ≤ r.x0 ∧ r.x0 ≤ r.x1 ∧ r.x1 ≤ d.x1 ∧
      d.y0 ≤ r.y0 ∧ r.y0 ≤ r.y1 ∧ r.y1 ≤ d.y1 := by
  obtain ⟨count, idx⟩ := layout_components ok
  refine ⟨count, fun i hi => ?_⟩
  have ord := (facts.params ok ⟨i, hi⟩ red).2
  have geom := idx i hi
  have rect : (g.comp i).rect = compRect (tileRect h.siz tile) (h.siz.components[i]'(count ▸ hi)) := by
    unfold JPEG2000.Tier2.Geometry.ofHeader at geom
    dsimp only at geom
    split at geom <;> try contradiction
    rw [Array.getElem?_eq_getElem (count ▸ hi)] at geom
    dsimp only at geom
    split at geom <;> try contradiction
    exact congrArg JPEG2000.Tier2.Geometry.TileCompGeom.rect (Except.ok.inj geom).symm
  dsimp only
  refine ⟨?_, ord.1, ?_, ?_, ord.2, ?_⟩
  all_goals rw [rect]; apply cdiv_mono; apply cdiv_mono
  · exact Nat.le_max_right ..
  · exact Nat.min_le_right ..
  · exact Nat.le_max_right ..
  · exact Nat.min_le_right ..

end HeaderFacts

end JPEG2000.Spec.Resources
