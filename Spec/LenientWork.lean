import Spec.LenientLocal

/-!
# Header, packet and coding-pass budgets of a lenient decode
(Plan.md §3 rule 3, §4 theorems S3 and S5; T.800 B.12, D.3)

The strict budgets hold for the data that lenient decoding keeps:

* `parseHeader_within`: the header is within the geometry and structure limits (`HeaderWithin`);
* `tilePackets_work`: the packet loop of a tile runs only if its progression work is within
  `maxPackets`, and its coding passes count towards `maxCodingPasses`, also when the loop stops at
  a bad packet;
* `lenient_work`: the tiles of an image are at most `maxTiles`, each within the packet quota,
  and their coding passes together are at most `maxCodingPasses`.

These are statements about decodes that give an image. For the bounds on every input, errors
included, see `Spec/LenientHeader.lean` (the header facts that the step meters of `Spec/Resources`
use), `Spec/LenientReads.lean` (tiles, packets and passes) and `Spec/LenientStages.lean` (work of
the stages up to the inverse wavelet transform).
-/

namespace JPEG2000.Spec.Lenient

open JPEG2000.Lenient Header TilePart JPEG2000.Progression JPEG2000.Tier2.Packet

private theorem bind_ok {α β : Type} {x : Except Error α} {f : α → Except Error β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem lift_ok {α : Type} {x : Except Error α} {r r' : Report} {a : α}
    (h : (liftM x : LM α) r = .ok (a, r')) : x = .ok a := by
  cases x with
  | error => cases h
  | ok b => cases h; rfl

private theorem run_ok {α β : Type} {m : LM α} {k : α → LM β} {r r' : Report} {b : β}
    (h : (m >>= k) r = .ok (b, r')) : ∃ a r1, m r = .ok (a, r1) ∧ k a r1 = .ok (b, r') := by
  obtain ⟨⟨a, r1⟩, h1, h2⟩ := bind_ok h
  exact ⟨a, r1, h1, h2⟩

/-! ## The header -/

private theorem locate_size {L : Limits} {data : ByteArray} {r r' : Report} {c : Box.Container}
    (ok : locate L data r = .ok (c, r')) : data.size ≤ L.maxInputBytes := by
  cases h : L.check (.atOffset .box 0) .inputBytes data.size with
  | ok => exact (Limits.check_eq_ok_iff ..).1 h
  | error e =>
    have failed : Box.parseFile L data = .error e := by
      unfold Box.parseFile Box.parseFileAux
      rw [h]; rfl
    have limit : e.isLimit = true := by
      obtain ⟨rfl, _⟩ := Limits.checkLe_eq_error h
      rfl
    unfold locate Lenient.attempt at ok
    simp only [failed, limit, ↓reduceIte] at ok
    cases ok

/-- **S3 for the lenient header**: the same bounds as for `Header.parse`. -/
theorem parseHeader_within {L : Limits} {data : ByteArray} {r r' : Report} {h : Header}
    (ok : parseHeader L data r = .ok (h, r')) : Resources.HeaderWithin L data h := by
  unfold parseHeader at ok
  obtain ⟨c, _, hl, ok⟩ := run_ok ok
  obtain ⟨_, _, _, ok⟩ := run_ok ok
  obtain ⟨⟨mh, _⟩, _, _, ok⟩ := run_ok ok
  obtain ⟨_, _, hg, ok⟩ := run_ok ok
  obtain ⟨_, _, _, ok⟩ := run_ok ok
  obtain ⟨⟨_, _⟩, _, _, ok⟩ := run_ok ok
  obtain ⟨_, _, _, ok⟩ := run_ok ok
  obtain ⟨_, _, _, ok⟩ := run_ok ok
  obtain ⟨_, _, _, ok⟩ := run_ok ok
  obtain ⟨_, _, _, ok⟩ := run_ok ok
  obtain ⟨_, _, _, ok⟩ := run_ok ok
  obtain ⟨tot, _, hw, ok⟩ := run_ok ok
  cases ok
  have work := lift_ok hw
  exact ⟨locate_size hl, rfl, (Resources.checkGeometry_ok_iff L mh).1 (lift_ok hg), tot, work,
    Resources.checkWork_within work⟩

/-! ## Packets -/

/-- `P` holds for the state after a packet loop, whether it finished or stopped at an error. -/
private def Both (P : LoopState → Prop) : Except (Error × LoopState) LoopState → Prop
  | .ok s => P s
  | .error (_, s) => P s

private theorem Both.bind {P : LoopState → Prop} {x : Except (Error × LoopState) LoopState}
    {k : LoopState → Except (Error × LoopState) LoopState} (hx : Both P x)
    (hk : ∀ s, P s → Both P (k s)) : Both P (x >>= k) := by
  cases x with
  | error => exact hx
  | ok s => exact hk s hx

section
variable {P : LoopState → Prop}

private theorem both_range {f : LoopState → Nat → Except (Error × LoopState) LoopState}
    (hf : ∀ s k, P s → Both P (f s k)) : ∀ (n a : Nat) (s : LoopState), P s →
    Both P (forRange a n f s)
  | 0, _, _, hs => hs
  | n + 1, a, s, hs => (hf s a hs).bind fun s' h => both_range hf n (a + 1) s' h

private theorem both_fold {α : Type} {f : LoopState → α → Except (Error × LoopState) LoopState}
    (hf : ∀ s x, P s → Both P (f s x)) : ∀ (xs : List α) (s : LoopState), P s →
    Both P (xs.foldlM f s)
  | [], _, hs => hs
  | x :: xs, s, hs => by
    rw [List.foldlM_cons]
    exact (hf s x hs).bind fun s' h => both_fold hf xs s' h

private theorem both_volume {f : LoopState → PacketId → Except (Error × LoopState) LoopState}
    (hf : ∀ s p, P s → Both P (f s p)) (g : Layout) (v : Volume) (s : LoopState) (hs : P s) :
    Both P (forVolume g v f s) := by
  unfold forVolume
  split
  · exact both_range (fun _ _ h => both_range (fun _ _ h => both_range (fun _ _ h =>
      both_range (fun _ _ h => hf _ _ h) _ _ _ h) _ _ _ h) _ _ _ h) _ _ _ hs
  · exact both_range (fun _ _ h => both_range (fun _ _ h => both_range (fun _ _ h =>
      both_range (fun _ _ h => hf _ _ h) _ _ _ h) _ _ _ h) _ _ _ h) _ _ _ hs
  · exact both_fold (fun _ _ h => both_range (fun _ _ h => hf _ _ h) _ _ _ h) _ _ hs

private theorem both_volumes (g : Layout) : ∀ (vs prev : List Volume)
    (f : LoopState → PacketId → Except (Error × LoopState) LoopState) (s : LoopState),
    (∀ s p, P s → Both P (f s p)) → P s → Both P (forVolumes g prev vs f s)
  | [], _, _, _, _, hs => hs
  | v :: vs, prev, f, s, hf, hs => by
    unfold forVolumes
    refine (both_volume (fun s p h => ?_) g v s hs).bind fun s' h => both_volumes g vs _ f s' hf h
    split
    · exact h
    · exact hf s p h

end

private theorem packetStep_passes {L : Limits} {coding : Coding} {base : Array (Array Nat)}
    {same : Bool} {pb : Nat} (s : LoopState) (p : PacketId) (hs : pb + s.passes ≤ L.maxCodingPasses) :
    Both (fun s => pb + s.passes ≤ L.maxCodingPasses) (packetStep L coding base same pb s p) := by
  unfold packetStep
  dsimp only
  cases s.precs[((base.getD p.comp #[]).getD p.res 0) + p.prec]? with
  | none => exact hs
  | some st =>
    dsimp only
    cases decodePacket L coding.sop coding.eph s.seq p.layer st same s.hdr s.body with
    | error => exact hs
    | ok q =>
      obtain ⟨st', info, hdr, body⟩ := q
      simp only [bind, Except.bind]
      cases hc : L.check JPEG2000.Tier2.Packet.loc .codingPasses
        (pb + (s.passes + info.newPasses)) with
      | error => exact hs
      | ok => exact (Limits.check_eq_ok_iff ..).1 hc

/-- **Packet work of one tile.** If the packets of a tile were read, completely or up to a bad
packet, then its progression work was within `maxPackets` before the first packet, and its
coding passes with those of the earlier tiles are within `maxCodingPasses`. -/
theorem tilePackets_work {L : Limits} {h : Header} {data : ByteArray} {tp : TileParams}
    {hs : Option JPEG2000.Tier2.Headers.HeaderStream} {pb : Nat} {r r' : Report} {t : TileCodeBlocks}
    (prior : pb ≤ L.maxCodingPasses) (ok : tilePackets L h data tp hs pb r = .ok (t, r')) :
    (∃ g c, Layout.ofHeader h tp.index = .ok (g, c) ∧
      iterationWork g c.progression c.poc ≤ L.maxPackets) ∧
    pb + t.passes ≤ L.maxCodingPasses := by
  unfold tilePackets at ok
  obtain ⟨⟨g, c⟩, _, hg, ok⟩ := run_ok ok
  obtain ⟨_, _, hw, ok⟩ := run_ok ok
  obtain ⟨⟨precs, base, spans⟩, _, _, ok⟩ := run_ok ok
  obtain ⟨⟨buf, parts⟩, _, _, ok⟩ := run_ok ok
  refine ⟨⟨g, c, lift_ok hg, ?_⟩, ?_⟩
  · rw [iterationWork_eq_idx]
    exact (Limits.check_eq_ok_iff ..).1 (lift_ok hw)
  · dsimp only at ok
    rw [← forPackets_eq_idx] at ok
    have loop {init : LoopState} {x : Except (Error × LoopState) LoopState}
        (start : pb + init.passes ≤ L.maxCodingPasses)
        (run : forPackets g c.progression c.poc (packetStep L c base hs.isNone pb) init = x) :
        Both (fun s => pb + s.passes ≤ L.maxCodingPasses) x :=
      run ▸ both_volumes g _ [] _ init (fun s p h => packetStep_passes s p h) start
    unfold stopAt at ok
    split at ok
    · rename_i s heq
      have b := loop (by exact prior) heq
      unfold Lenient.attempt at ok
      dsimp only at ok
      split at ok
      · rename_i a hc
        cases ok
        unfold checkConsumed at hc
        repeat' split at hc
        all_goals cases hc
        all_goals exact b
      · split at ok <;> cases ok
        exact b
    · rename_i e s heq
      have b := loop (by exact prior) heq
      split at ok <;> cases ok
      exact b

/-! ## The image -/

/-- Coding passes that were read for a tile. -/
def storePasses : Option TileCodeBlocks → Nat
  | some x => x.passes
  | none => 0

private theorem readTile_work {L : Limits} {h : Header} {data : ByteArray} {tp : TileParams}
    {ranks : Array Nat} {pb : Nat} {r r' : Report} {store : Option TileCodeBlocks}
    (prior : pb ≤ L.maxCodingPasses) (ok : readTile L h data tp ranks pb r = .ok (store, r')) :
    (∀ x, store = some x → ∃ g c, Layout.ofHeader h tp.index = .ok (g, c) ∧
      iterationWork g c.progression c.poc ≤ L.maxPackets) ∧
    pb + storePasses store ≤ L.maxCodingPasses := by
  unfold readTile Lenient.attempt at ok
  cases hs : JPEG2000.Tier2.Headers.headerStreamAt h data tp ranks <;> simp only [hs] at ok
  rotate_left
  · rw [map_eq_pure_bind] at ok
    obtain ⟨x, _, hx, ok⟩ := run_ok ok
    cases ok
    obtain ⟨quota, passes⟩ := tilePackets_work prior hx
    exact ⟨fun _ _ => quota, passes⟩
  · split at ok <;> cases ok
    exact ⟨fun _ h => (by cases h), prior⟩

private theorem grid_work {L : Limits} {h : Header} {data : ByteArray} {reduce : Nat}
    {idx : Array (Array Nat)} : ∀ (ts : List Nat) (s : Nat × Nat)
    (b : (Array NativeOutput.OutputComponent × Nat) × Report) (out : _),
    s.1 ≤ L.maxCodingPasses →
    Parallel.interleave (readStep L h data idx)
      (fun s job => Lenient.tile L h data reduce job.1.1 job.1.2 job.2 >>= commit L h reduce s)
      ts s b = .ok out →
    ∃ os : List (TileRead L h data reduce), os.map (·.index) = ts ∧
      (os.map (·.tile)).foldlM (fun ds ct => NativeOutput.writeTile L h.siz reduce ct.layout
        ct.coding ds ct.sources) b.1.1 = .ok out.2.1.1 ∧
      (∀ o ∈ os, ∀ x, o.store = some x → ∃ g c, Layout.ofHeader h o.index = .ok (g, c) ∧
        iterationWork g c.progression c.poc ≤ L.maxPackets) ∧
      s.1 + (os.map fun o => storePasses o.store).sum ≤ L.maxCodingPasses
  | [], _, _, _, prior, ok => by cases ok; exact ⟨[], rfl, rfl, by simp, prior⟩
  | t :: ts, s, b, out, prior, ok => by
    unfold Parallel.interleave at ok
    obtain ⟨⟨⟨⟨t', store⟩, before⟩, s'⟩, hr, ok⟩ := bind_ok ok
    obtain ⟨b', hb, ok⟩ := bind_ok ok
    obtain ⟨⟨ct, after⟩, hd, hb⟩ := bind_ok hb
    obtain ⟨q, hp, hb⟩ := bind_ok hb
    obtain ⟨planes, hw, hp⟩ := bind_ok hp
    cases hp; cases hb
    have rest := ok
    have read : t' = t ∧ ((store = none ∧ before = {}) ∨ ∃ tp ∈ h.tiles, tp.index = t ∧
          ∃ ranks passes, readTile L h data tp ranks passes {} = .ok (store, before)) ∧
        (∀ x, store = some x → ∃ g c, Layout.ofHeader h t = .ok (g, c) ∧
          iterationWork g c.progression c.poc ≤ L.maxPackets) ∧
        s'.1 = s.1 + storePasses store ∧ s'.1 ≤ L.maxCodingPasses := by
      obtain ⟨passes, j⟩ := s
      unfold readStep at hr
      dsimp only at hr
      cases hj : h.tiles[j]? with
      | none =>
        rw [hj] at hr; cases hr
        exact ⟨rfl, .inl ⟨rfl, rfl⟩, fun _ h => (by cases h), rfl, prior⟩
      | some tp =>
        rw [hj] at hr
        by_cases e : tp.index = t
        · simp only [e, ↓reduceIte] at hr
          obtain ⟨⟨a, r⟩, h3, hr⟩ := bind_ok hr
          obtain ⟨quota, sum⟩ := readTile_work prior h3
          cases hr
          refine ⟨rfl, .inr ⟨tp, Array.mem_of_getElem? hj, e, _, _, h3⟩, e ▸ quota, ?_⟩
          cases a with
          | none => exact ⟨rfl, prior⟩
          | some x => exact ⟨rfl, sum⟩
        · simp only [e, ↓reduceIte] at hr
          cases hr
          exact ⟨rfl, .inl ⟨rfl, rfl⟩, fun _ h => (by cases h), rfl, prior⟩
    obtain ⟨rfl, read, quota, step, next⟩ := read
    obtain ⟨os, h1, h2, h3, h4⟩ := grid_work ts _ _ _ next rest
    refine ⟨⟨t', store, before, ct, after, read, hd⟩ :: os, by simp [h1], ?_, ?_, ?_⟩
    · simp only [List.map_cons, List.foldlM_cons]
      rw [show NativeOutput.writeTile L h.siz reduce ct.layout ct.coding b.1.1 ct.sources =
        .ok planes from hw]
      exact h2
    · intro o ho
      rcases List.mem_cons.1 ho with rfl | ho
      · exact quota
      · exact h3 o ho
    · simp only [List.map_cons, List.sum_cons]
      rw [step] at h4
      omega

/-- **Work of a lenient decode.** The header is within the limits of strict decoding. The image
is composed of one reconstruction per tile of the grid, at most `maxTiles`. Every tile whose
packets were read passed the packet quota `maxPackets`, and the coding passes of all tiles
together, which is all that Tier-1 can decode, are at most `maxCodingPasses`. -/
theorem lenient_work {L : Limits} {data : ByteArray} {reduce : Nat} {out : LenientImage}
    (ok : decodeCodestreamLenient L data reduce = .ok out) :
    reduce ≤ L.maxDecompLevels ∧ Resources.HeaderWithin L data out.image.header ∧
    ∃ (os : List (TileRead L out.image.header data reduce))
      (initial ds : Array NativeOutput.OutputComponent),
      os.map (·.index) = List.range (numTiles out.image.header.siz) ∧ os.length ≤ L.maxTiles ∧
      NativeOutput.allocOutput L out.image.header.siz reduce = .ok initial ∧
      (os.map (·.tile)).foldlM (fun ds ct => NativeOutput.writeTile L out.image.header.siz reduce
        ct.layout ct.coding ds ct.sources) initial = .ok ds ∧
      out.image.comps = ds.map .native ∧
      (∀ o ∈ os, ∀ x, o.store = some x →
        ∃ g c, Layout.ofHeader out.image.header o.index = .ok (g, c) ∧
          iterationWork g c.progression c.poc ≤ L.maxPackets) ∧
      (os.map fun o => storePasses o.store).sum ≤ L.maxCodingPasses := by
  unfold decodeCodestreamLenient at ok
  obtain ⟨_, hr, ok⟩ := bind_ok ok
  obtain ⟨⟨h, r⟩, hh, ok⟩ := bind_ok ok
  obtain ⟨⟨image, damage⟩, hn, ok⟩ := bind_ok ok
  cases ok
  have within := parseHeader_within hh
  unfold Lenient.nativeFromHeader at hn
  obtain ⟨initial, _, ha, hn⟩ := run_ok hn
  obtain ⟨idx, _, _, hn⟩ := run_ok hn
  obtain ⟨⟨ds, sat⟩, _, ht, hn⟩ := run_ok hn
  cases hn
  rw [tiles_interleave] at ht
  obtain ⟨q, hq, ht⟩ := bind_ok ht
  obtain ⟨os, h1, h2, h3, h4⟩ := grid_work _ _ _ _ (Nat.zero_le _) hq
  have eq : q.2.1.1 = ds := by
    have := Except.ok.inj ht
    rw [this]
  rw [eq] at h2
  refine ⟨(Limits.check_eq_ok_iff ..).1 hr, within, os, initial, ds, h1, ?_, lift_ok ha, h2, rfl,
    h3, by simpa using h4⟩
  have := congrArg List.length h1
  simp only [List.length_map, List.length_range] at this
  rw [this]
  exact within.2.2.1.2.2.2.1

end JPEG2000.Spec.Lenient
