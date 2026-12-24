import JPEG2000.Lenient
import Spec.C9

/-!
# Lenient decoding: the parsers and the packet loop extend the strict ones
(Plan.md §4 theorem S5, §12 "lenient is conservative (= strict on valid streams)";
T.800 A.4, A.7, B.9, B.10, B.12)

`Agrees s m` relates a strict step `s` to its lenient version `m`, a step that carries the
damage report: equal on strict success, equal when no damage was added, and never successful
after a strict limit error. It is closed under `bind` and under the recovery points `attempt`
and `stopAt`, so the header parser (`parseHeader_agrees`) and the packet decoder of a tile
(`readTile_agrees`) follow by composition.
-/

namespace JPEG2000.Spec.Lenient

open JPEG2000.Lenient Bytes Marker Header TilePart Tier2.Geometry Tier2.Packet _root_.JPEG2000.Progression

/-! ## Reports -/

private theorem Report.ext' {a b : Report} (h : a.regions = b.regions) (t : a.total = b.total) :
    a = b := by cases a; cases b; simp_all

/-- Joining an empty report changes nothing. -/
theorem append_empty (r : Report) : r.append {} = r :=
  Report.ext' (by simp [Report.append]) (by simp [Report.append])

/-- `add` counts one more region. -/
theorem add_total (r : Report) (d : Damage) : (r.add d).total = r.total + 1 := by
  unfold Report.add; split <;> rfl

/-- `append` adds the counts. -/
theorem append_total (a b : Report) : (a.append b).total = a.total + b.total := rfl

/-! ## Agreement of a strict step with its lenient version -/

/-- A lenient step only adds damage to the report. -/
def Mono {α : Type} (m : LM α) : Prop := ∀ r a r', m r = .ok (a, r') → r.total ≤ r'.total

/-- The lenient step `m` is a conservative extension of the strict step `s`. -/
structure Agrees {α : Type} (s : Except Error α) (m : LM α) : Prop where
  /-- Strict success: the same value, no damage. -/
  ok : ∀ a r, s = .ok a → m r = .ok (a, r)
  /-- The report never shrinks. -/
  mono : Mono m
  /-- Lenient success without damage: strict decoding succeeds with the same value. -/
  clean : ∀ a r r', m r = .ok (a, r') → r'.total = r.total → s = .ok a
  /-- A strict limit error is an error of the lenient step. -/
  limit : ∀ e r, s = .error e → e.isLimit = true → ∃ e', m r = .error e'

/-- A pure step adds no damage. -/
theorem mono_pure {α : Type} (a : α) : Mono (pure a : LM α) := by
  intro r b r' h; cases h; exact Nat.le_refl _

/-- A failing step returns no report. -/
theorem mono_throw {α : Type} (e : Error) : Mono (throw e : LM α) := by
  intro r b r' h; cases h

/-- A strict step adds no damage. -/
theorem mono_lift {α : Type} (x : Except Error α) : Mono (liftM x : LM α) := by
  intro r b r' h
  cases x <;> cases h
  exact Nat.le_refl _

/-- Sequencing keeps `Mono`. -/
theorem mono_bind {α β : Type} {m : LM α} {k : α → LM β} (hm : Mono m) (hk : ∀ a, Mono (k a)) :
    Mono (m >>= k) := by
  intro r b r' h
  change (m r >>= fun p => k p.1 p.2) = _ at h
  cases e : m r with
  | error => rw [e] at h; cases h
  | ok p => rw [e] at h; exact Nat.le_trans (hm _ _ _ e) (hk _ _ _ _ h)

/-- A recovery point only adds damage. -/
theorem mono_attempt {α β : Type} {g : Region} {x : Except Error α} {k : α → LM β}
    {other : Error → LM β} (hk : ∀ a, Mono (k a)) (ho : ∀ e, Mono (other e)) :
    Mono (attempt g x k other) := by
  intro r b r' h
  unfold attempt at h
  split at h
  · exact hk _ _ _ _ h
  · split at h
    · cases h
    · have := ho _ _ _ _ h
      rw [add_total] at this; omega

/-- A strict step agrees with itself. -/
theorem Agrees.lift {α : Type} (x : Except Error α) : Agrees x (liftM x : LM α) := by
  refine ⟨?_, mono_lift x, ?_, ?_⟩
  · rintro a r rfl; rfl
  · intro a r r' h _
    cases x <;> cases h; rfl
  · rintro e r rfl _; exact ⟨e, rfl⟩

/-- `Agrees` for a returned value. -/
theorem Agrees.pure {α : Type} (a : α) : Agrees (.ok a) (Pure.pure a : LM α) := Agrees.lift (.ok a)

/-- `Agrees` for a fatal error. -/
theorem Agrees.throw {α : Type} (e : Error) : Agrees (.error e : Except Error α) (throw e : LM α) :=
  Agrees.lift (.error e)

/-- `Agrees` is closed under sequencing. -/
theorem Agrees.bind {α β : Type} {s : Except Error α} {m : LM α} {f : α → Except Error β}
    {k : α → LM β} (h : Agrees s m) (hk : ∀ a, Agrees (f a) (k a)) : Agrees (s >>= f) (m >>= k) := by
  have run (r : Report) : (m >>= k) r = (m r >>= fun p => k p.1 p.2) := rfl
  refine ⟨?_, mono_bind h.mono fun a => (hk a).mono, ?_, ?_⟩
  · intro b r e
    cases hs : s with
    | error => rw [hs] at e; cases e
    | ok a => rw [hs] at e; rw [run, h.ok a r hs]; exact (hk a).ok b r e
  · intro b r r' e t
    rw [run] at e
    cases hm : m r with
    | error => rw [hm] at e; cases e
    | ok p =>
      rw [hm] at e
      have m1 := h.mono _ _ _ hm
      have m2 := (hk p.1).mono _ _ _ e
      rw [h.clean p.1 r p.2 hm (by omega)]
      exact (hk p.1).clean b _ _ e (by omega)
  · intro e r hs lim
    cases ha : s with
    | error e0 =>
      rw [ha] at hs; cases hs
      obtain ⟨e', he⟩ := h.limit e r ha lim
      exact ⟨e', by rw [run, he]; rfl⟩
    | ok a =>
      rw [ha] at hs
      obtain ⟨e', he⟩ := (hk a).limit e r hs lim
      exact ⟨e', by rw [run, h.ok a r ha]; exact he⟩

/-- `Agrees.bind` where the second step may use that the strict first step succeeded. -/
theorem Agrees.bind_ok {α β : Type} {s : Except Error α} {m : LM α} {f : α → Except Error β}
    {k : α → LM β} (h : Agrees s m) (mk : ∀ a, Mono (k a)) (hk : ∀ a, s = .ok a → Agrees (f a) (k a)) :
    Agrees (s >>= f) (m >>= k) := by
  have run (r : Report) : (m >>= k) r = (m r >>= fun p => k p.1 p.2) := rfl
  refine ⟨?_, mono_bind h.mono mk, ?_, ?_⟩
  · intro b r e
    cases hs : s with
    | error => rw [hs] at e; cases e
    | ok a => rw [hs] at e; rw [run, h.ok a r hs]; exact (hk a hs).ok b r e
  · intro b r r' e t
    rw [run] at e
    cases hm : m r with
    | error => rw [hm] at e; cases e
    | ok p =>
      rw [hm] at e
      have m1 := h.mono _ _ _ hm
      have m2 := mk p.1 _ _ _ e
      have hs := h.clean p.1 r p.2 hm (by omega)
      rw [hs]
      exact (hk p.1 hs).clean b _ _ e (by omega)
  · intro e r hs lim
    cases ha : s with
    | error e0 =>
      rw [ha] at hs; cases hs
      obtain ⟨e', he⟩ := h.limit e r ha lim
      exact ⟨e', by rw [run, he]; rfl⟩
    | ok a =>
      rw [ha] at hs
      obtain ⟨e', he⟩ := (hk a ha).limit e r hs lim
      exact ⟨e', by rw [run, h.ok a r ha]; exact he⟩

/-- A last change of the value keeps `Agrees` if it leaves every strict result alone. -/
theorem Agrees.map_id {α : Type} {s : Except Error α} {m : LM α} {g : α → α} (h : Agrees s m)
    (same : ∀ a, s = .ok a → g a = a) : Agrees s (m >>= fun a => Pure.pure (g a)) := by
  have := h.bind_ok (f := Except.ok) (k := fun a => Pure.pure (g a)) (fun _ => mono_pure _)
    fun a ok => by rw [same a ok]; exact .pure a
  have e : (s >>= Except.ok) = s := by cases s <;> rfl
  rwa [e] at this

/-- A recovery point extends the strict step followed by its continuation. -/
theorem Agrees.attempt {α β : Type} {g : Region} {x : Except Error α} {f : α → Except Error β}
    {k : α → LM β} {other : Error → LM β} (hk : ∀ a, Agrees (f a) (k a))
    (ho : ∀ e, Mono (other e)) : Agrees (x >>= f) (attempt g x k other) := by
  cases x with
  | ok a => exact hk a
  | error e0 =>
    refine ⟨?_, mono_attempt (fun a => (hk a).mono) ho, ?_, ?_⟩
    · intro a r h; cases h
    · intro a r r' h t
      unfold JPEG2000.Lenient.attempt at h
      simp only at h
      split at h
      · cases h
      · have := ho _ _ _ _ h
        rw [add_total] at this; omega
    · intro e r h lim
      cases h
      exact ⟨e0, by simp only [JPEG2000.Lenient.attempt, lim, ↓reduceIte]⟩

/-- `attempt` that returns the strict value. -/
theorem Agrees.attempt' {α : Type} {g : Region} {x : Except Error α} {other : Error → LM α}
    (ho : ∀ e, Mono (other e)) : Agrees x (JPEG2000.Lenient.attempt g x Pure.pure other) := by
  have := Agrees.attempt (g := g) (x := x) (f := Except.ok) (fun a => Agrees.pure a) ho
  have e : (x >>= Except.ok) = x := by cases x <;> rfl
  rwa [e] at this

/-! ## Container and tile-parts -/

/-- The search for the codestream in the input extends the strict one. -/
theorem locate_agrees (L : Limits) (data : ByteArray) :
    Agrees (Box.parseFile L data) (locate L data) :=
  .attempt' fun e => by split <;> first | exact mono_lift _ | exact mono_throw _

private theorem partLoop_mono (c : Ctx) :
    ∀ fuel st r, Mono (partLoop c fuel st r)
  | 0, st, r => mono_attempt (fun _ => mono_pure _) fun _ => mono_pure _
  | fuel + 1, st, r => by
    unfold partLoop
    split
    · exact mono_attempt (fun _ => mono_pure _) fun _ => mono_pure _
    · split
      · exact mono_pure _
      · split
        · exact mono_attempt (fun _ => mono_pure _) fun _ => mono_pure _
        · refine mono_attempt (fun _ => partLoop_mono c fuel _ _) fun _ => ?_
          split
          · exact partLoop_mono c fuel _ _
          · exact mono_pure _
          · split
            · exact mono_throw _
            · exact mono_pure _

/-- The tile-part loop extends the strict one. -/
theorem partLoop_agrees (c : Ctx) :
    ∀ fuel st r, Agrees (tilePartLoop c fuel st r) (partLoop c fuel st r)
  | 0, st, r => .attempt' fun _ => mono_pure _
  | fuel + 1, st, r => by
    unfold partLoop tilePartLoop
    cases r.u16be with
    | error => exact .attempt' fun _ => mono_pure _
    | ok p =>
      obtain ⟨m, r'⟩ := p
      dsimp only
      by_cases h1 : (m == Code.EOC) = true
      · simp only [h1, ↓reduceIte]; exact .pure _
      by_cases h2 : (m != Code.SOT) = true
      · simp only [h1, h2, ↓reduceIte]; exact .attempt' fun _ => mono_pure _
      simp only [h1, h2]
      refine Eq.mp (congrArg (fun s => Agrees s _) ?_) (Agrees.attempt
        (f := fun s => tilePartLoop c fuel s.1 s.2)
        (fun s => partLoop_agrees c fuel s.1 s.2) fun _ => ?_)
      · cases readTilePart c st r <;> rfl
      · split
        · exact partLoop_mono c fuel _ _
        · exact mono_pure _
        · split
          · exact mono_throw _
          · exact mono_pure _

private theorem tileLoop_mono (L : Limits) (corr : Bool) (parts : Array (Array TilePartHeader)) :
    ∀ n i packets acc, Mono (tileLoop L corr parts n i packets acc)
  | 0, _, _, _ => mono_pure _
  | n + 1, i, packets, acc => by
    unfold tileLoop
    dsimp only
    split
    · exact tileLoop_mono L corr parts n _ _ _
    · refine mono_attempt (fun _ => mono_bind (mono_lift _) fun _ => tileLoop_mono L corr parts n _ _ _)
        fun _ => ?_
      split <;> exact tileLoop_mono L corr parts n _ _ _

/-- Grouping the tile-parts into tiles extends the strict loop. -/
theorem tileLoop_agrees (L : Limits) (corr : Bool) (parts : Array (Array TilePartHeader)) :
    ∀ n i packets acc,
      Agrees (assembleTiles L corr parts n i packets acc) (tileLoop L corr parts n i packets acc)
  | 0, _, _, _ => .pure _
  | n + 1, i, packets, acc => by
    unfold tileLoop assembleTiles
    dsimp only
    split
    · exact tileLoop_agrees L corr parts n _ _ _
    · refine Eq.mp (congrArg (fun s => Agrees s _) ?_) (Agrees.attempt
        (fun t => Agrees.bind (.lift (L.check (.atOffset .marker
            (((parts[i]?.getD #[])[0]?.map (·.pos)).getD 0)) .packets (packets + t.plt.size)))
          fun _ => tileLoop_agrees L corr parts n (i + 1) (packets + t.plt.size) (acc.push t))
        fun _ => ?_)
      · cases assembleTile corr i (parts[i]?.getD #[]) with
        | error => rfl
        | ok t =>
          simp only [Bind.bind, Except.bind]
          split <;> simp_all
      · split <;> exact tileLoop_mono L corr parts n _ _ _

/-- The tile-part parser extends the strict one. -/
theorem tileParts_agrees (L : Limits) (mh : MainHeader) (r : Reader) :
    Agrees (parseTileParts L mh r) (tileParts L mh r) :=
  .bind (.lift _) fun _ => .bind_ok (partLoop_agrees _ _ _ _)
    (fun _ => mono_bind (tileLoop_mono _ _ _ _ _ _ _) fun _ => mono_pure _) fun st loop =>
      .map_id (tileLoop_agrees ..) fun ts ok => by
        have size := loop_size _ _ _ loop
        have within := Nat.not_lt.2 (assembleTiles_grid (by simpa using size) ok)
        simp only [within, decide_false, trim_false]

private theorem mergeTiles_mono (ppm : Bool) (f : Tile → Except Error TileParams) :
    ∀ ts acc, Mono (mergeTiles ppm f ts acc)
  | [], _ => mono_pure _
  | t :: ts, acc => mono_attempt (fun _ => mergeTiles_mono ppm f ts _) fun _ => by
      split
      · exact mono_throw _
      · exact mergeTiles_mono ppm f ts _

/-- Merging the coding parameters of the tiles extends the strict traversal. -/
theorem mergeTiles_agrees (ppm : Bool) (f : Tile → Except Error TileParams) :
    ∀ ts acc, Agrees (ts.foldlM (fun acc t => acc.push <$> f t) acc) (mergeTiles ppm f ts acc)
  | [], _ => .pure _
  | t :: ts, acc => by
    rw [List.foldlM_cons, bind_map_left]
    exact .attempt (fun tp => mergeTiles_agrees ppm f ts (acc.push tp)) fun _ => by
      split
      · exact mono_throw _
      · exact mergeTiles_mono ppm f ts _

private theorem merge_size (f : Tile → Except Error TileParams) :
    ∀ (ts : List Tile) (acc out : Array TileParams),
      ts.foldlM (fun acc t => acc.push <$> f t) acc = .ok out → out.size = acc.size + ts.length
  | [], _, _, ok => by cases ok; rfl
  | t :: ts, acc, out, ok => by
    rw [List.foldlM_cons, bind_map_left] at ok
    cases h : f t with
    | error => rw [h] at ok; cases ok
    | ok tp =>
      rw [h] at ok
      have := merge_size f ts _ _ ok
      simp only [Array.size_push] at this
      simp only [List.length_cons]; omega

/-- A further check between two steps keeps `Agrees` if it accepts every value of the strict step. -/
theorem Agrees.bind_check {α β : Type} {s : Except Error α} {m : LM α} {f : α → Except Error β}
    {k : α → LM β} {check : α → Except Error Unit} (h : Agrees s m)
    (accepts : ∀ a, s = .ok a → check a = .ok ()) (hk : ∀ a, Agrees (f a) (k a)) :
    Agrees (s >>= f) (m >>= fun a => liftM (check a) >>= fun _ => k a) := by
  have checked : Agrees s (m >>= fun a => liftM (check a) >>= fun _ => Pure.pure a) := by
    have step {a : α} {r r' : Report} {b : α} (e : (liftM (check a) >>= fun _ => Pure.pure a : LM α) r =
        .ok (b, r')) : b = a ∧ r' = r := by
      cases hc : check a with
      | error => rw [hc] at e; cases e
      | ok => rw [hc] at e; cases e; exact ⟨rfl, rfl⟩
    have run (r : Report) : (m >>= fun a => liftM (check a) >>= fun _ => Pure.pure a) r =
        (m r >>= fun p => (liftM (check p.1) >>= fun _ => Pure.pure p.1 : LM α) p.2) := rfl
    refine ⟨fun a r e => ?_, mono_bind h.mono fun _ => mono_bind (mono_lift _) fun _ => mono_pure _,
      fun a r r' e t => ?_, fun e r hs lim => ?_⟩
    · rw [run, h.ok a r e]
      change (liftM (check a) >>= fun _ => Pure.pure a : LM α) r = _
      rw [accepts a e]; rfl
    · rw [run] at e
      cases hm : m r with
      | error => rw [hm] at e; cases e
      | ok p =>
        rw [hm] at e
        obtain ⟨rfl, rfl⟩ := step e
        exact h.clean _ _ _ hm t
    · obtain ⟨e', he⟩ := h.limit e r hs lim
      exact ⟨e', by rw [run, he]; rfl⟩
  have := checked.bind hk
  simpa only [bind_assoc, pure_bind] using this

/-- The lenient header parser extends `Header.parse`. The second count of the resolutions runs only
if a tile was left out, so it refuses nothing that strict parsing accepts. -/
theorem parseHeader_agrees (L : Limits) (data : ByteArray) :
    Agrees (Header.parse L data) (parseHeader L data) := by
  unfold Header.parse parseCodestreamIn parseHeader
  refine .bind (locate_agrees L data) fun c => .bind (.lift _) fun r => .bind (.lift _) fun mh =>
    .bind (.lift _) fun _ => .bind (.lift _) fun defaults => .bind (.lift _) fun p =>
    .bind (tileParts_agrees _ _ _) fun ts => .bind (.lift _) fun _ => .bind (.lift _) fun ov => ?_
  rw [Array.mapM_eq_foldlM, ← Array.foldlM_toList]
  refine .bind_check (mergeTiles_agrees _ _ _ _) (fun tps ok => ?_) fun tps =>
    .bind (.lift _) fun _ => .pure _
  have size := merge_size _ _ _ _ ok
  exact ite_eq_left (by simpa using size)

/-! ## Packets -/

/-- Forget the state that the lenient packet loop returns with an error. -/
def forget {α : Type} (x : Except (Error × LoopState) α) : Except Error α := x.mapError Prod.fst

private theorem forget_bind {α β : Type} (x : Except (Error × LoopState) α)
    (k : α → Except (Error × LoopState) β) :
    forget (x >>= k) = forget x >>= fun a => forget (k a) := by cases x <;> rfl

section
variable {β : Type} (f : β → PacketId → Except (Error × LoopState) β)

private theorem forget_range (g : β → Nat → Except (Error × LoopState) β) (s n : Nat) (b : β) :
    forget (forRange s n g b) = forRange s n (fun b k => forget (g b k)) b := by
  induction n generalizing s b with
  | zero => rfl
  | succ n ih => simp only [forRange, forget_bind, ih]

private theorem forget_foldlM {α : Type} (g : β → α → Except (Error × LoopState) β) (xs : List α)
    (b : β) : forget (xs.foldlM g b) = xs.foldlM (fun b x => forget (g b x)) b := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => simp only [List.foldlM_cons, forget_bind, ih]

private theorem forget_volume (g : Layout) (v : Volume) (b : β) :
    forget (forVolume g v f b) = forVolume g v (fun b p => forget (f b p)) b := by
  unfold forVolume
  split
  · simp only [forLRCP, forget_range]
  · simp only [forRLCP, forget_range]
  · simp only [forPosition, forget_foldlM, forget_range]

private theorem forget_volumes (g : Layout) (vs : List Volume) (prev : List Volume) (b : β) :
    forget (forVolumes g prev vs f b) = forVolumes g prev vs (fun b p => forget (f b p)) b := by
  induction vs generalizing prev b with
  | nil => rfl
  | cons v vs ih =>
    simp only [forVolumes, forget_bind, forget_volume, ih]
    congr 2
    funext b p
    split <;> rfl

/-- The packet loop commutes with forgetting the state of a failure. -/
theorem forget_packets (g : Layout) (o : Marker.Progression) (poc : Array PocEntry) (b : β) :
    forget (forPackets g o poc f b) = forPackets g o poc (fun b p => forget (f b p)) b :=
  forget_volumes f g _ _ b

end

/-- Stopping the packet loop only adds damage. -/
theorem mono_stopAt {β : Type} {t : Nat} {x : Except (Error × LoopState) LoopState}
    {k other : LoopState → LM β} (hk : ∀ s, Mono (k s)) (ho : ∀ s, Mono (other s)) :
    Mono (stopAt t x k other) := by
  intro r b r' h
  unfold stopAt at h
  split at h
  · exact hk _ _ _ _ h
  · split at h
    · cases h
    · have := ho _ _ _ _ h
      rw [add_total] at this; omega

/-- `stopAt` extends a strict loop that fails with the same error. -/
theorem Agrees.stopAt {β : Type} {t : Nat} {x : Except (Error × LoopState) LoopState}
    {f : LoopState → Except Error β} {k other : LoopState → LM β}
    (hk : ∀ s, Agrees (f s) (k s)) (ho : ∀ s, Mono (other s)) :
    Agrees (forget x >>= f) (JPEG2000.Lenient.stopAt t x k other) := by
  cases x with
  | ok a => exact hk a
  | error p =>
    refine ⟨?_, mono_stopAt (fun a => (hk a).mono) ho, ?_, ?_⟩
    · intro a r h; cases h
    · intro a r r' h t
      unfold JPEG2000.Lenient.stopAt at h
      simp only at h
      split at h
      · cases h
      · have := ho _ _ _ _ h
        rw [add_total] at this; omega
    · intro e r h lim
      cases h
      exact ⟨p.1, by simp only [JPEG2000.Lenient.stopAt, lim, ↓reduceIte]⟩

/-- The packet callback inside `decodeTilePacketsWith`. -/
def strictStep (L : Limits) (coding : Coding) (base : Array (Array Nat)) (same : Bool)
    (passesBefore : Nat) (s : LoopState) (p : PacketId) : Except Error LoopState := do
  let idx := ((base.getD p.comp #[]).getD p.res 0) + p.prec
  let some st := s.precs[idx]? | throw (.malformed JPEG2000.Tier2.Packet.loc "precinct index out of range")
  let precs := s.precs.setIfInBounds idx default
  let (st, info, hdr, body) ←
    decodePacket L coding.sop coding.eph s.seq p.layer st same s.hdr s.body
  let passes := s.passes + info.newPasses
  L.check JPEG2000.Tier2.Packet.loc .codingPasses (passesBefore + passes)
  return { precs := precs.setIfInBounds idx st, hdr, body, seq := s.seq + 1,
           empty := s.empty + (if info.empty then 1 else 0),
           sops := s.sops + (if info.sop then 1 else 0),
           hdrBytes := s.hdrBytes + info.headerBytes,
           bodyBytes := s.bodyBytes + info.bodyBytes, passes }

/-- One lenient packet step is the strict one with the state added to its error. -/
theorem forget_packetStep (L : Limits) (coding : Coding) (base : Array (Array Nat)) (same : Bool)
    (passesBefore : Nat) (s : LoopState) (p : PacketId) :
    forget (packetStep L coding base same passesBefore s p) =
      strictStep L coding base same passesBefore s p := by
  unfold packetStep strictStep
  dsimp only
  cases s.precs[((base.getD p.comp #[]).getD p.res 0) + p.prec]? with
  | none => rfl
  | some st =>
    dsimp only
    cases decodePacket L coding.sop coding.eph s.seq p.layer st same s.hdr s.body with
    | error => rfl
    | ok q =>
      obtain ⟨st', info, hdr, body⟩ := q
      simp only [bind, Except.bind]
      cases L.check JPEG2000.Tier2.Packet.loc .codingPasses
        (passesBefore + (s.passes + info.newPasses)) <;> rfl

/-- The lenient packet decoder of a tile extends `decodeWithStream`. -/
theorem tilePackets_agrees (L : Limits) (h : Header) (data : ByteArray) (tp : TileParams)
    (hs : Option JPEG2000.Tier2.Headers.HeaderStream) (passes : Nat) :
    Agrees (JPEG2000.Tier2.Headers.decodeWithStream L h data tp hs passes)
      (tilePackets L h data tp hs passes) := by
  unfold JPEG2000.Tier2.Headers.decodeWithStream decodeTilePacketsWith tilePackets
  simp only [bind_assoc, Option.isNone_map, iterationWork_eq_idx, iterationWorkIdx]
  refine .bind (.lift _) fun p => .bind (.lift _) fun _ => .bind (.lift _) fun q =>
    .bind (.lift _) fun b => ?_
  have loop (init : LoopState) :
      Agrees (forPackets p.1 p.2.progression p.2.poc (strictStep L p.2 q.2.1 hs.isNone passes) init >>=
          fun s => checkConsumed tp hs (collect tp.index q.2.2 b.2 b.1.size hs.isNone s))
        (JPEG2000.Lenient.stopAt tp.index (forVolumesIdx (Index.build p.1) p.1 #[]
            (volumes p.1 p.2.progression p.2.poc) (packetStep L p.2 q.2.1 hs.isNone passes) init)
          (fun s =>
            JPEG2000.Lenient.attempt
              (.packets tp.index (collect tp.index q.2.2 b.2 b.1.size hs.isNone s).packets)
              (checkConsumed tp hs (collect tp.index q.2.2 b.2 b.1.size hs.isNone s)) Pure.pure
              fun _ => Pure.pure (collect tp.index q.2.2 b.2 b.1.size hs.isNone s))
          fun s => Pure.pure (collect tp.index q.2.2 b.2 b.1.size hs.isNone s)) := by
    have e := forget_packets (packetStep L p.2 q.2.1 hs.isNone passes) p.1 p.2.progression p.2.poc init
    rw [forPackets_eq_idx] at e
    simp only [forget_packetStep] at e
    rw [← e]
    exact .stopAt (fun s => .attempt' fun _ => mono_pure _) (fun _ => mono_pure _)
  cases hs <;> exact loop _

/-- Reading the packets of a tile extends the strict steps. -/
theorem readTile_agrees (L : Limits) (h : Header) (data : ByteArray) (tp : TileParams)
    (ranks : Array Nat) (passes : Nat) :
    Agrees (do
        let hs ← JPEG2000.Tier2.Headers.headerStreamAt h data tp ranks
        let x ← JPEG2000.Tier2.Headers.decodeWithStream L h data tp hs passes
        Pure.pure (some x))
      (readTile L h data tp ranks passes) :=
  .attempt (fun hs => .bind (tilePackets_agrees L h data tp hs passes) fun x => .pure (some x))
    fun _ => mono_pure _

/-- The assignment of `PPM` chunks extends the strict one. -/
theorem chunkIndex_agrees (L : Limits) (h : Header) :
    Agrees (if h.ppm.segments.isEmpty then Pure.pure #[] else JPEG2000.Tier2.Headers.ppmChunkIndex L h)
      (chunkIndex L h) := by
  unfold chunkIndex
  split
  · exact .pure _
  · exact .attempt' fun _ => by split <;> first | exact mono_pure _ | exact mono_throw _

end JPEG2000.Spec.Lenient
