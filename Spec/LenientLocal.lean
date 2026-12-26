import Spec.Lenient

/-!
# Lenient decoding is local
(Plan.md §4 theorem S5 "Local, visible failure"; T.800 B.3, B-12, B-14, G.1)

`lenient_local`: in every successful lenient decode, each output sample inside the rectangle of a
tile is the G.1 value of that tile's own reconstruction. That reconstruction is `Lenient.tile`
applied to the packets that `readTile` read for this tile. So damage elsewhere cannot change the
samples of a tile. `undamaged_tile` adds that a tile without damage has its strict reconstruction.
The proof needs that the reduced rectangles of different tiles are disjoint (`tiles_disjoint`).
-/

namespace JPEG2000.Spec.Lenient

open JPEG2000.Lenient Header TilePart Tier2.Packet
open JPEG2000.NativeOutput (OutputComponent Source writeTile writeComponent)

private theorem bind_ok {α β : Type} {x : Except Error α} {f : α → Except Error β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-! ## Tile rectangles -/

/-- A point lies in a rectangle. -/
def Mem (X Y : Nat) (r : Rect) : Prop := r.x0 ≤ X ∧ X < r.x1 ∧ r.y0 ≤ Y ∧ Y < r.y1

private theorem cdiv_mono {a b : Nat} (le : a ≤ b) (d : Nat) : cdiv a d ≤ cdiv b d :=
  Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right le d) 1)

/-- The rectangle of a component in the layout of tile `t`. -/
theorem comp_rect {h : Header} {t : Nat} {g : Progression.Layout} {coding : Coding}
    (ok : Progression.Layout.ofHeader h t = .ok (g, coding)) {i : Nat} (hi : i < g.numComps) :
    t < numTiles h.siz ∧ ∃ c, h.siz.components[i]? = some c ∧
      (g.comp i).rect = compRect (tileRect h.siz t) c := by
  unfold Progression.Layout.ofHeader at ok
  dsimp only at ok
  split at ok
  · cases ok
  rename_i ht
  obtain ⟨cs, hm, ok⟩ := bind_ok ok
  cases ok
  refine ⟨by omega, ?_⟩
  rw [Array.mapM_eq_mapM_toList] at hm
  cases hl : (Array.range h.siz.csiz).toList.mapM fun c => JPEG2000.Tier2.Geometry.ofHeader h t c with
  | error => rw [hl] at hm; cases hm
  | ok ys =>
    rw [hl] at hm; cases hm
    change i < ys.toArray.size at hi
    have hi' : i < ys.length := by simpa using hi
    obtain ⟨c, hc, geom⟩ := mapM_ok hl i ys[i] (List.getElem?_eq_getElem hi')
    have : c = i := by
      obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.mp hc
      rw [← e]; simp
    subst this
    unfold JPEG2000.Tier2.Geometry.ofHeader at geom
    dsimp only at geom
    split at geom
    · cases geom
    split at geom
    · rename_i comp hcomp
      split at geom
      · refine ⟨comp, hcomp, ?_⟩
        have := congrArg JPEG2000.Tier2.Geometry.TileCompGeom.rect (Except.ok.inj geom).symm
        simp only [Progression.Layout.comp, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
          List.getElem?_eq_getElem hi', Option.getD_some]
        exact this
      · cases geom
    · cases geom

private theorem edge {o s p p' lo hi : Nat} (lt : p < p') (d k : Nat) :
    cdivPow (cdiv (min (o + (p + 1) * s) hi) d) k ≤ cdivPow (cdiv (max (o + p' * s) lo) d) k := by
  refine cdiv_mono (cdiv_mono ?_ _) _
  have := Nat.mul_le_mul_right s (show p + 1 ≤ p' from lt)
  omega

/-- Different tiles have disjoint reduced rectangles on every component grid. -/
theorem tiles_disjoint {h : Header} {t t' : Nat} {g g' : Progression.Layout} {c c' : Coding}
    (a : Progression.Layout.ofHeader h t = .ok (g, c))
    (b : Progression.Layout.ofHeader h t' = .ok (g', c')) {i reduce X Y : Nat}
    (hi : i < g.numComps) (hi' : i < g'.numComps)
    (ma : Mem X Y (Assemble.reduceRect (g.comp i).rect reduce))
    (mb : Mem X Y (Assemble.reduceRect (g'.comp i).rect reduce)) : t = t' := by
  obtain ⟨ht, comp, hc, ra⟩ := comp_rect a hi
  obtain ⟨ht', comp', hc', rb⟩ := comp_rect b hi'
  rw [hc] at hc'; cases hc'
  rw [ra] at ma
  rw [rb] at mb
  have nx : numTilesX h.siz ≠ 0 := by
    intro e; unfold numTiles at ht; rw [e, Nat.zero_mul] at ht; omega
  unfold Mem Assemble.reduceRect compRect tileRect at ma mb
  simp only [nx, ↓reduceIte] at ma mb
  obtain ⟨a1, a2, a3, a4⟩ := ma
  obtain ⟨b1, b2, b3, b4⟩ := mb
  have col : t % numTilesX h.siz = t' % numTilesX h.siz := by
    rcases Nat.lt_trichotomy (t % numTilesX h.siz) (t' % numTilesX h.siz) with l | e | l
    · have := edge (o := h.siz.xtosiz.toNat) (s := h.siz.xtsiz.toNat) (lo := h.siz.xosiz.toNat)
        (hi := h.siz.xsiz.toNat) l comp.dx.toNat reduce
      omega
    · exact e
    · have := edge (o := h.siz.xtosiz.toNat) (s := h.siz.xtsiz.toNat) (lo := h.siz.xosiz.toNat)
        (hi := h.siz.xsiz.toNat) l comp.dx.toNat reduce
      omega
  have row : t / numTilesX h.siz = t' / numTilesX h.siz := by
    rcases Nat.lt_trichotomy (t / numTilesX h.siz) (t' / numTilesX h.siz) with l | e | l
    · have := edge (o := h.siz.ytosiz.toNat) (s := h.siz.ytsiz.toNat) (lo := h.siz.yosiz.toNat)
        (hi := h.siz.ysiz.toNat) l comp.dy.toNat reduce
      omega
    · exact e
    · have := edge (o := h.siz.ytosiz.toNat) (s := h.siz.ytsiz.toNat) (lo := h.siz.yosiz.toNat)
        (hi := h.siz.ysiz.toNat) l comp.dy.toNat reduce
      omega
  rw [← Nat.div_add_mod t (numTilesX h.siz), ← Nat.div_add_mod t' (numTilesX h.siz), row, col]

/-! ## Placement -/

private theorem map_ok {α β : Type} (xs : Array α) (f : (i : Nat) → α → i < xs.size → Except Error β)
    {out : Array β} (ok : xs.mapFinIdxM f = .ok out) :
    xs.size = out.size ∧ ∀ i (hi : i < xs.size), ∃ b, out[i]? = some b ∧ f i xs[i] hi = .ok b := by
  have loop (k j : Nat) (inv : k + j = xs.size) (acc : Array β) (sz : acc.size = j)
      (hk : Array.mapFinIdxM.map xs f k j inv acc = .ok out) :
      xs.size = out.size ∧ (∀ i < j, out[i]? = acc[i]?) ∧
      ∀ i (hi : i < xs.size), j ≤ i → ∃ b, out[i]? = some b ∧ f i xs[i] hi = .ok b := by
    induction k generalizing j acc with
    | zero =>
      simp [Array.mapFinIdxM.map, pure, Except.pure] at hk
      subst out
      exact ⟨by omega, fun _ _ => rfl, fun _ _ _ => by omega⟩
    | succ k ih =>
      rw [Array.mapFinIdxM.map] at hk
      obtain ⟨b, hb, hk⟩ := bind_ok hk
      obtain ⟨hout, earlier, suffix⟩ := ih (j + 1) (by omega) (acc.push b) (by simp [sz]) hk
      refine ⟨hout, fun i hi => ?_, fun i hi hji => ?_⟩
      · rw [earlier i (by omega), Array.getElem?_push, ite_eq_right (by omega)]
      · by_cases e : i = j
        · subst i
          exact ⟨b, by rw [earlier j (by omega), Array.getElem?_push, sz, ite_eq_left rfl], hb⟩
        · exact suffix i hi (by omega)
  obtain ⟨sz, _, h⟩ := loop xs.size 0 (by omega) #[] rfl ok
  exact ⟨sz, fun i hi => h i hi (Nat.zero_le _)⟩

/-- The output sample that tile `ct` gives at the point `(X, Y)` of component `i`: the G.1 value
of its own reconstruction. -/
def tileSample (s : Marker.SIZ) (reduce i : Nat) (ct : Decode.CenteredTile) (X Y : Nat) :
    Option Int :=
  let r := Assemble.reduceRect (ct.layout.comp i).rect reduce
  let F := if (ct.layout.comp i).params.transform == .reversible53 then 0
           else Assemble.fracBitsOf s (ct.coding.mctApplies s) i
  ct.sources[i]?.bind fun src => s.components[i]?.bind fun c =>
    (src.get? ((Y - r.y0) * src.width + (X - r.x0))).map
      (Spec.MCT.reconIrrev c.signed c.depth.toNat F)

/-- The sample at `(X, Y)` of component `i` of the output, whose rectangle is `R`. -/
private def at? (ds : Array OutputComponent) (R : Rect) (i X Y : Nat) : Option Int :=
  ds[i]?.bind fun d => d.get? ((Y - R.y0) * R.width + (X - R.x0))

private theorem write_parts {L : Limits} {s : Marker.SIZ} {reduce : Nat} {ct : Decode.CenteredTile}
    {ds out : Array OutputComponent}
    (ok : writeTile L s reduce ct.layout ct.coding ds ct.sources = .ok out) (i : Nat)
    (hi : i < s.components.size) :
    i < ct.layout.numComps ∧ ∃ d q src c, ds[i]? = some d ∧ out[i]? = some q ∧
      ct.sources[i]? = some src ∧ s.components[i]? = some c ∧ d.format = c ∧
      d.rect = Assemble.reduceRect (compRect (imageRect s) c) reduce ∧
      writeComponent L d (Assemble.reduceRect (ct.layout.comp i).rect reduce)
        (if (ct.layout.comp i).params.transform == .reversible53 then 0
         else Assemble.fracBitsOf s (ct.coding.mctApplies s) i) src = .ok q := by
  unfold writeTile at ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  split at ok
  · rename_i counts
    obtain ⟨_, at_⟩ := map_ok _ _ ok
    have hi' : i < ds.size := counts.1 ▸ hi
    obtain ⟨q, hq, hw⟩ := at_ i hi'
    refine ⟨counts.2.1 ▸ hi', ds[i], q, ct.sources[i]'(counts.2.2 ▸ hi'), s.components[i],
      Array.getElem?_eq_getElem _, hq, Array.getElem?_eq_getElem _, Array.getElem?_eq_getElem _, ?_⟩
    dsimp only at hw
    split at hw
    · cases hw
    rename_i same
    split at hw
    · cases hw
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at same
    exact ⟨same.1, same.2, hw⟩
  · cases ok

/-- The rectangle of component `i` in the output. -/
def outRect (s : Marker.SIZ) (reduce : Nat) (c : Marker.Component) : Rect :=
  Assemble.reduceRect (compRect (imageRect s) c) reduce

private theorem write_at {L : Limits} {s : Marker.SIZ} {reduce : Nat} {ct : Decode.CenteredTile}
    {ds out : Array OutputComponent}
    (ok : writeTile L s reduce ct.layout ct.coding ds ct.sources = .ok out) {i : Nat}
    {c : Marker.Component} (hc : s.components[i]? = some c) {X Y : Nat} :
    i < ct.layout.numComps ∧
    (Mem X Y (Assemble.reduceRect (ct.layout.comp i).rect reduce) →
      Mem X Y (outRect s reduce c) ∧ at? out (outRect s reduce c) i X Y = tileSample s reduce i ct X Y) ∧
    (¬ Mem X Y (Assemble.reduceRect (ct.layout.comp i).rect reduce) → Mem X Y (outRect s reduce c) →
      at? out (outRect s reduce c) i X Y = at? ds (outRect s reduce c) i X Y) := by
  obtain ⟨hi, _⟩ := Array.getElem?_eq_some_iff.mp hc
  obtain ⟨hg, d, q, src, c', hd, hq, hs, hc', fmt, rect, hw⟩ := write_parts ok i hi
  rw [hc] at hc'; cases hc'
  refine ⟨hg, ?_⟩
  have fits : NativeOutput.fitsTile d.rect (Assemble.reduceRect (ct.layout.comp i).rect reduce) src = true := by
    cases h : NativeOutput.fitsTile d.rect (Assemble.reduceRect (ct.layout.comp i).rect reduce) src with
    | true => rfl
    | false => rw [Spec.NativeOutput.writeComponent_badGeometry _ _ _ _ _ h] at hw; cases hw
  obtain ⟨_, _, inside, outside⟩ := Spec.NativeOutput.writeComponent_spec hw
  have grid : outRect s reduce c = d.rect := rect.symm
  rw [grid]
  unfold at? tileSample
  simp only [hd, hq, hs, hc, Option.bind_some]
  rw [← fmt]
  generalize Assemble.reduceRect (ct.layout.comp i).rect reduce = r at *
  simp only [NativeOutput.fitsTile, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Rect.width,
    Rect.height] at fits
  obtain ⟨⟨⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩, f6⟩, f7⟩, f8⟩ := fits
  unfold Mem
  constructor
  · rintro ⟨m1, m2, m3, m4⟩
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, ?_⟩
    have := inside (X - r.x0) (Y - r.y0) (by omega) (by omega)
    rwa [show r.y0 - d.rect.y0 + (Y - r.y0) = Y - d.rect.y0 by omega,
      show r.x0 - d.rect.x0 + (X - r.x0) = X - d.rect.x0 by omega] at this
  · rintro miss ⟨m1, m2, m3, m4⟩
    refine outside _ _ (by unfold Rect.width; omega) (by unfold Rect.height; omega) ?_
    unfold WideOutput.Inside
    omega

/-- Placing tiles that do not contain a point keeps its sample. -/
private theorem writes_miss {L : Limits} {s : Marker.SIZ} {reduce i X Y : Nat} {c : Marker.Component}
    (hc : s.components[i]? = some c) (inside : Mem X Y (outRect s reduce c)) :
    ∀ (cts : List Decode.CenteredTile) (ds out : Array OutputComponent),
    cts.foldlM (fun ds ct => writeTile L s reduce ct.layout ct.coding ds ct.sources) ds = .ok out →
    (∀ ct ∈ cts, i < ct.layout.numComps →
      ¬ Mem X Y (Assemble.reduceRect (ct.layout.comp i).rect reduce)) →
    at? out (outRect s reduce c) i X Y = at? ds (outRect s reduce c) i X Y
  | [], _, _, ok, _ => by cases ok; rfl
  | ct :: cts, ds, out, ok, miss => by
    rw [List.foldlM_cons] at ok
    obtain ⟨mid, hm, ok⟩ := bind_ok ok
    rw [writes_miss hc inside cts mid out ok fun ct h => miss ct (List.mem_cons_of_mem _ h)]
    obtain ⟨hg, _, h⟩ := write_at (X := X) (Y := Y) hm hc
    exact h (miss ct List.mem_cons_self hg) inside

/-! ## The tiles of a lenient decode -/

/-- One tile of a lenient decode: what was read for it, and its reconstruction. -/
structure TileRead (L : Limits) (h : Header) (data : ByteArray) (reduce : Nat) where
  /-- Tile index. -/
  index : Nat
  /-- The packets that were read. -/
  store : Option TileCodeBlocks
  /-- Damage found while reading them. -/
  before : Report
  /-- The reconstruction. -/
  tile : Decode.CenteredTile
  /-- All damage of the tile. -/
  after : Report
  /-- The packets come from the tile's own tile-parts, or the tile is missing. -/
  read : (store = none ∧ before = {}) ∨ ∃ tp ∈ h.tiles, tp.index = index ∧
    ∃ ranks passes, readTile L h data tp ranks passes {} = .ok (store, before)
  /-- The reconstruction uses these packets only. -/
  decoded : Lenient.tile L h data reduce index store before = .ok (tile, after)

private theorem grid_tiles {L : Limits} {h : Header} {data : ByteArray} {reduce : Nat}
    {idx : Array (Array Nat)} : ∀ (ts : List Nat) (s : Nat × Nat)
    (b : (Array OutputComponent × Nat) × Report) (out : _),
    Parallel.interleave (readStep L h data idx)
      (fun s job => Lenient.tile L h data reduce job.1.1 job.1.2 job.2 >>= commit L h reduce s)
      ts s b = .ok out →
    ∃ os : List (TileRead L h data reduce), os.map (·.index) = ts ∧
      (os.map (·.tile)).foldlM (fun ds ct => writeTile L h.siz reduce ct.layout ct.coding ds ct.sources)
        b.1.1 = .ok out.2.1.1
  | [], _, _, _, ok => by cases ok; exact ⟨[], rfl, rfl⟩
  | t :: ts, s, b, out, ok => by
    unfold Parallel.interleave at ok
    obtain ⟨⟨⟨⟨t', store⟩, before⟩, s'⟩, hr, ok⟩ := bind_ok ok
    obtain ⟨b', hb, ok⟩ := bind_ok ok
    obtain ⟨⟨ct, after⟩, hd, hb⟩ := bind_ok hb
    obtain ⟨q, hp, hb⟩ := bind_ok hb
    obtain ⟨planes, hw, hp⟩ := bind_ok hp
    cases hp; cases hb
    obtain ⟨os, h1, h2⟩ := grid_tiles ts _ _ _ ok
    have read : t' = t ∧ ((store = none ∧ before = {}) ∨ ∃ tp ∈ h.tiles, tp.index = t ∧
        ∃ ranks passes, readTile L h data tp ranks passes {} = .ok (store, before)) := by
      obtain ⟨passes, j⟩ := s
      unfold readStep at hr
      dsimp only at hr
      cases hj : h.tiles[j]? with
      | none => rw [hj] at hr; cases hr; exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
      | some tp =>
        rw [hj] at hr
        by_cases e : tp.index = t
        · simp only [e, ↓reduceIte] at hr
          obtain ⟨⟨a, r⟩, h3, hr⟩ := bind_ok hr
          cases hr
          exact ⟨rfl, .inr ⟨tp, Array.mem_of_getElem? hj, e, _, _, h3⟩⟩
        · simp only [e, ↓reduceIte] at hr
          cases hr; exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    obtain ⟨rfl, read⟩ := read
    refine ⟨⟨t', store, before, ct, after, read, hd⟩ :: os, by simp [h1], ?_⟩
    simp only [List.map_cons, List.foldlM_cons]
    rw [show writeTile L h.siz reduce ct.layout ct.coding b.1.1 ct.sources = .ok planes from hw]
    exact h2

private theorem tile_layout {L : Limits} {h : Header} {data : ByteArray} {reduce : Nat}
    (o : TileRead L h data reduce) :
    Progression.Layout.ofHeader h o.index = .ok (o.tile.layout, o.tile.coding) := by
  have strict {y ct} (ok : Decode.centeredTile L h data reduce o.index y = .ok ct) :
      Progression.Layout.ofHeader h o.index = .ok (ct.layout, ct.coding) := by
    unfold Decode.centeredTile at ok
    obtain ⟨⟨g, c⟩, hg, ok⟩ := bind_ok ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok; exact hg
  have dec := o.decoded
  unfold Lenient.tile at dec
  split at dec
  · obtain ⟨⟨g, c⟩, hg, dec⟩ := bind_ok dec
    dsimp only at dec
    split at dec
    · obtain ⟨ct, hc, dec⟩ := bind_ok dec
      have := strict hc
      injection dec with e
      injection e with e _
      rw [← e]; exact this
    · obtain ⟨ct, hc, dec⟩ := bind_ok dec
      have := strict hc
      injection dec with e
      injection e with e _
      rw [← e]; exact this
  · obtain ⟨ct, hc, dec⟩ := bind_ok dec
    have := strict hc
    injection dec with e
    injection e with e _
    rw [← e]; exact this

/-- **S5, locality.** A lenient decode reconstructs every tile of the grid from the packets of
that tile, and each sample of the image inside a tile's rectangle is the sample of this
reconstruction, whatever happened to the other tiles. -/
theorem lenient_local {L : Limits} {data : ByteArray} {reduce : Nat} {out : LenientImage}
    (ok : decodeCodestreamLenient L data reduce = .ok out) :
    ∃ os : List (TileRead L out.image.header data reduce),
      os.map (·.index) = List.range (numTiles out.image.header.siz) ∧
      ∀ o ∈ os, ∀ i c, out.image.header.siz.components[i]? = some c → ∀ X Y,
        Mem X Y (Assemble.reduceRect (o.tile.layout.comp i).rect reduce) →
        (out.image.comps[i]?).bind (·.get? ((Y - (outRect out.image.header.siz reduce c).y0) *
            (outRect out.image.header.siz reduce c).width +
            (X - (outRect out.image.header.siz reduce c).x0))) =
          tileSample out.image.header.siz reduce i o.tile X Y := by
  unfold decodeCodestreamLenient at ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨⟨h, r⟩, _, ok⟩ := bind_ok ok
  obtain ⟨⟨image, damage⟩, hn, ok⟩ := bind_ok ok
  cases ok
  unfold Lenient.nativeFromHeader at hn
  obtain ⟨⟨initial, r1⟩, _, hn⟩ := bind_ok hn
  obtain ⟨⟨idx, r2⟩, _, hn⟩ := bind_ok hn
  obtain ⟨⟨⟨ds, sat⟩, r3⟩, ht, hn⟩ := bind_ok hn
  cases hn
  dsimp only at ht ⊢
  rw [tiles_interleave] at ht
  obtain ⟨q, hq, ht⟩ := bind_ok ht
  obtain ⟨os, hi, hw⟩ := grid_tiles _ _ _ _ hq
  have : q.2.1.1 = ds := by
    have := Except.ok.inj ht
    rw [this]
  rw [this] at hw
  refine ⟨os, hi, fun o ho i c hc X Y mem => ?_⟩
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem ho
  rw [List.map_append, List.map_cons, List.foldlM_append] at hw
  obtain ⟨d1, _, hw⟩ := bind_ok hw
  rw [List.foldlM_cons] at hw
  obtain ⟨d2, h2, hw⟩ := bind_ok hw
  obtain ⟨hg, hit, _⟩ := write_at (X := X) (Y := Y) h2 hc
  obtain ⟨inside, hit⟩ := hit mem
  have rest := writes_miss hc inside _ _ _ hw fun ct hct hg' mem' => by
    obtain ⟨o', ho', rfl⟩ := List.mem_map.mp hct
    have e := tiles_disjoint (tile_layout o) (tile_layout o') hg hg' mem mem'
    have nd : (List.range (numTiles h.siz)).Nodup := List.nodup_range
    rw [← hi, List.map_append, List.map_cons, List.nodup_append] at nd
    exact (List.nodup_cons.mp nd.2.1).1 (e ▸ List.mem_map.mpr ⟨o', ho', rfl⟩)
  rw [← hit, ← rest]
  unfold at?
  rw [Array.getElem?_map]
  cases ds[i]? <;> rfl

private theorem writes_shape {L : Limits} {s : Marker.SIZ} {reduce : Nat} :
    ∀ (cts : List Decode.CenteredTile) (ds out : Array OutputComponent),
    cts.foldlM (fun ds ct => writeTile L s reduce ct.layout ct.coding ds ct.sources) ds = .ok out →
    (out.map fun d => (d.rect, d.format)) = ds.map fun d => (d.rect, d.format)
  | [], _, _, ok => by cases ok; rfl
  | ct :: cts, ds, out, ok => by
    rw [List.foldlM_cons] at ok
    obtain ⟨mid, hm, ok⟩ := bind_ok ok
    rw [writes_shape cts mid out ok]
    obtain ⟨sz, _, _, _, place⟩ := Spec.NativeOutput.writeTile_spec hm
    apply Array.ext
    · simpa using sz.symm
    · intro i h1 h2
      have hi : i < ds.size := by simpa using h2
      obtain ⟨q, _, hq, _, hr, hf, _, _⟩ := place i hi
      simp only [Array.getElem?_eq_getElem (sz ▸ hi), Option.some.injEq] at hq
      simp [hq, hr, hf]

/-- The output of a lenient decode has the grids and formats of the header, and stays within the
sample and byte limits, damaged or not. -/
theorem lenient_output {L : Limits} {data : ByteArray} {reduce : Nat} {out : LenientImage}
    (ok : decodeCodestreamLenient L data reduce = .ok out) :
    let grids := NativeOutput.layout out.image.header.siz reduce
    out.image.reduce = reduce ∧
      (∃ ds : Array OutputComponent, out.image.comps = ds.map .native ∧
        (ds.map fun d => (d.rect, d.format)) = grids) ∧
      NativeOutput.cells grids ≤ L.maxWorkSamples ∧
      NativeOutput.decodedBytes grids ≤ L.maxDecodedBytes := by
  unfold decodeCodestreamLenient at ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨⟨h, r⟩, _, ok⟩ := bind_ok ok
  obtain ⟨⟨image, damage⟩, hn, ok⟩ := bind_ok ok
  cases ok
  unfold Lenient.nativeFromHeader at hn
  obtain ⟨⟨initial, r1⟩, ha, hn⟩ := bind_ok hn
  obtain ⟨⟨idx, r2⟩, _, hn⟩ := bind_ok hn
  obtain ⟨⟨⟨ds, sat⟩, r3⟩, ht, hn⟩ := bind_ok hn
  cases hn
  replace ha : NativeOutput.allocOutput L h.siz reduce = .ok initial := by
    cases e : NativeOutput.allocOutput L h.siz reduce with
    | error => rw [e] at ha; cases ha
    | ok a => rw [e] at ha; cases ha; rfl
  dsimp only at ht ⊢
  rw [tiles_interleave] at ht
  obtain ⟨q, hq, ht⟩ := bind_ok ht
  obtain ⟨os, _, hw⟩ := grid_tiles _ _ _ _ hq
  have : q.2.1.1 = ds := by
    have := Except.ok.inj ht
    rw [this]
  rw [this] at hw
  obtain ⟨work, bytes, _, _⟩ := Spec.NativeOutput.allocOutput_spec ha
  exact ⟨rfl, ⟨ds, rfl, (writes_shape _ _ _ hw).trans
    (Spec.NativeOutput.allocOutput_bounds ha).1⟩, work, bytes⟩

/-- A tile without damage has the reconstruction of strict decoding. -/
theorem undamaged_tile {L : Limits} {h : Header} {data : ByteArray} {reduce : Nat}
    (o : TileRead L h data reduce) (clean : o.after.clean = true) :
    Decode.centeredTile L h data reduce o.index o.store = .ok o.tile := by
  have a := tile_agrees L h data reduce o.index o.store
  have m := a.mono _ _ _ o.decoded
  exact a.clean _ _ _ o.decoded (by simp [Report.clean] at clean; omega)

end JPEG2000.Spec.Lenient
