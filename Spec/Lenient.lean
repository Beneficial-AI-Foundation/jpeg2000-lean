import Spec.LenientTile

/-!
# Lenient decoding is a conservative extension of strict decoding
(Plan.md §4 theorem S5 "Local, visible failure", §12 "lenient is conservative")
-/

namespace JPEG2000.Spec.Lenient

open JPEG2000.Lenient Header TilePart Tier2.Packet

/-! ## The tile grid -/

/-- A step with its own report, joined to the report of the image. -/
private theorem Agrees.local {α : Type} {s : Except Error α} {m : LM α} (h : Agrees s m) :
    Agrees s (fun r : Report => (m {} >>= fun x => .ok (x.1, r.append x.2) : Except Error (α × Report))) := by
  have inv {r r' : Report} {a : α} (e : (m {} >>= fun x => .ok (x.1, r.append x.2) : Except Error (α × Report)) =
      .ok (a, r')) : ∃ r1, m {} = .ok (a, r1) ∧ r'.total = r.total + r1.total := by
    cases hm : m {} with
    | error => rw [hm] at e; cases e
    | ok x => obtain ⟨b, r1⟩ := x; rw [hm] at e; cases e; exact ⟨r1, rfl, append_total ..⟩
  refine ⟨fun a r ha => ?_, fun r a r' e => ?_, fun a r r' e q => ?_, fun e r he l => ?_⟩
  · show (m {} >>= _) = _
    rw [h.ok a {} ha]
    show Except.ok (a, r.append {}) = _
    rw [append_empty]
  · obtain ⟨_, _, h2⟩ := inv e; omega
  · obtain ⟨r1, h1, h2⟩ := inv e
    exact h.clean a {} r1 h1 (by have : ({} : Report).total = 0 := rfl; omega)
  · obtain ⟨e', h'⟩ := h.limit e {} he l
    exact ⟨e', by show (m {} >>= _) = _; rw [h']; rfl⟩

/-- `readStep` in `LM`. -/
private def readM (L : Limits) (h : Header) (data : ByteArray) (idx : Array (Array Nat))
    (s : Nat × Nat) (t : Nat) : LM ((Nat × Option TileCodeBlocks) × Nat × Nat) :=
  match (match h.tiles[s.2]? with | some tp => if tp.index = t then some tp else none | none => none) with
  | some tp => do
    let tcb ← readTile L h data tp (idx.getD s.2 #[]) s.1
    pure ((t, tcb), (match tcb with | some x => s.1 + x.passes | none => s.1), s.2 + 1)
  | none => pure ((t, none), s.1, s.2)

private theorem readStep_eq (L : Limits) (h : Header) (data : ByteArray) (idx : Array (Array Nat))
    (s : Nat × Nat) (t : Nat) : readStep L h data idx s t =
      (readM L h data idx s t {} >>= fun x => .ok ((x.1.1, x.2), x.1.2)) := by
  obtain ⟨passes, j⟩ := s
  unfold readStep readM
  dsimp only
  cases h.tiles[j]? with
  | none => rfl
  | some tp =>
    by_cases ht : tp.index = t
    · simp only [ht, ↓reduceIte]
      show _ = ((readTile L h data tp (idx.getD j #[]) passes {} >>= _) >>= _)
      cases readTile L h data tp (idx.getD j #[]) passes {} <;> rfl
    · simp only [ht, ↓reduceIte]
      rfl

private theorem readM_agrees (L : Limits) (h : Header) (data : ByteArray) (idx : Array (Array Nat))
    (s : Nat × Nat) (t : Nat) :
    Agrees (Decode.packetStep L h data idx s t) (readM L h data idx s t) := by
  obtain ⟨passes, j⟩ := s
  unfold Decode.packetStep readM
  dsimp only
  cases h.tiles[j]? with
  | none => exact .pure _
  | some tp =>
    by_cases ht : tp.index = t
    · simp only [ht, ↓reduceIte, Option.isSome_some, pure_bind]
      have := Agrees.bind (readTile_agrees L h data tp (idx.getD j #[]) passes)
        fun tcb => .pure ((t, tcb), (match tcb with | some x => passes + x.passes | none => passes), j + 1)
      simp only [bind_assoc, pure_bind] at this
      exact this
    · simp only [ht, ↓reduceIte]
      exact .pure _

private theorem interleave_cons {σ τ α β : Type} (f : σ → α → Except Error (β × σ))
    (g : τ → β → Except Error τ) (x : α) (xs : List α) (a : σ) (b : τ) :
    Parallel.interleave f g (x :: xs) a b =
      (f a x >>= fun y => g b y.1 >>= fun b' => Parallel.interleave f g xs y.2 b') := rfl

/-- One tile of the grid: read (`R`), reconstruct (`T`), place (`W`). -/
private theorem interleave_agrees {σ τ γ : Type} {P : σ → Nat → Except Error (γ × σ)}
    {R : σ → Nat → LM (γ × σ)} {S : γ → Except Error Decode.CenteredTile}
    {T : γ → LM Decode.CenteredTile} {W : τ → Decode.CenteredTile → Except Error τ}
    (hR : ∀ s t, Agrees (P s t) (R s t)) (hT : ∀ y, Agrees (S y) (T y)) :
    ∀ (ts : List Nat) (s : σ) (b : τ),
    Agrees (Parallel.interleave P (fun b y => S y >>= W b) ts s b)
      (fun r : Report => (Parallel.interleave
        (fun s t => R s t {} >>= fun x => .ok ((x.1.1, x.2), x.1.2))
        (fun (b : τ × Report) (y : γ × Report) => T y.1 y.2 >>= fun out =>
          W b.1 out.1 >>= fun q => .ok (q, b.2.append out.2)) ts s (b, r) >>= fun x =>
          .ok ((x.1, x.2.1), x.2.2) : Except Error ((σ × τ) × Report)))
  | [], s, b => .pure (s, b)
  | t :: ts, s, b => by
    have step : Agrees (P s t >>= fun y => S y.1 >>= fun out => W b out >>= fun q => .ok (y.2, q))
        (R s t >>= fun y => T y.1 >>= fun out => (liftM (W b out) : LM τ) >>= fun q =>
          Pure.pure (y.2, q)) :=
      .bind (hR s t) fun y => .bind (hT y.1) fun out => .bind (.lift _) fun q => .pure (y.2, q)
    have all := Agrees.bind (Agrees.local step) fun x =>
      interleave_agrees (W := W) hR hT ts x.1 x.2
    refine cast ?_ all
    congr 1
    · rw [interleave_cons]
      cases P s t with
      | error => rfl
      | ok y =>
        obtain ⟨y, s'⟩ := y
        simp only [Bind.bind, Except.bind]
        cases S y with
        | error => rfl
        | ok out =>
          dsimp only
          cases W b out <;> rfl
    · funext r
      rw [interleave_cons]
      simp only [Bind.bind, StateT.bind, Except.bind]
      cases R s t {} with
      | error => rfl
      | ok y =>
        obtain ⟨⟨y, s'⟩, r1⟩ := y
        dsimp only
        cases T y r1 with
        | error => rfl
        | ok x =>
          obtain ⟨out, r2⟩ := x
          dsimp only
          cases W b out <;> rfl

/-- The tile traversal of a strict decode. -/
private theorem withTiles_interleave {P α : Type} (L : Limits) (h : Header) (data : ByteArray)
    (initial : P) (tile : Nat → Option TileCodeBlocks → Except Error Decode.CenteredTile)
    (sat : Decode.CenteredTile → Nat) (write : P → Decode.CenteredTile → Except Error P)
    (finish : P → Nat → α) :
    Decode.withTiles L h data initial tile sat write finish =
      ((if h.ppm.segments.isEmpty then pure #[] else JPEG2000.Tier2.Headers.ppmChunkIndex L h) >>= fun idx =>
        Parallel.interleave (Decode.packetStep L h data idx)
          (fun s job => tile job.1 job.2 >>= Decode.placeOut sat write s)
          (List.range (numTiles h.siz)) (0, 0) (initial, 0) >>= fun r => .ok (finish r.2.1 r.2.2)) := by
  rw [Decode.withTiles_eq_par]
  unfold Decode.withTilesPar
  split <;>
  · refine congrArg (fun k => (_ : Except Error (Array (Array Nat))) >>= k) (funext fun idx => ?_)
    dsimp only
    simp only [Decode.packetStepPlan_eq]
    split
    · rw [Parallel.pipeline_eq _ _ _ _ _ (fun s job => tile job.1 job.2 >>= Decode.placeOut sat write s)
        (fun _ _ => rfl)]
      rfl
    · rfl

/-- The tile traversal of a lenient decode. -/
theorem tiles_interleave (L : Limits) (h : Header) (data : ByteArray) (reduce : Nat)
    (idx : Array (Array Nat)) (initial : Array NativeOutput.OutputComponent) (r : Report) :
    Lenient.tiles L h data reduce idx initial r =
      (Parallel.interleave (readStep L h data idx)
        (fun s job => Lenient.tile L h data reduce job.1.1 job.1.2 job.2 >>= commit L h reduce s)
        (List.range (numTiles h.siz)) (0, 0) ((initial, 0), r) >>= fun q => .ok q.2) := by
  unfold Lenient.tiles
  dsimp only
  split
  · rw [Parallel.pipeline_eq _ _ _ _ _ (fun s (job : Job) =>
      Lenient.tile L h data reduce job.1.1 job.1.2 job.2 >>= commit L h reduce s) (fun _ _ => rfl)]
    rfl
  · rfl

/-- `nativeFromHeader` extends the strict decoder of a parsed header. -/
theorem nativeFromHeader_agrees (L : Limits) (h : Header) (data : ByteArray) (reduce : Nat) :
    Agrees (Decode.nativeFromHeader L h data reduce) (Lenient.nativeFromHeader L h data reduce) := by
  unfold Decode.nativeFromHeader Lenient.nativeFromHeader
  refine .bind (.lift _) fun initial => ?_
  rw [withTiles_interleave]
  refine .bind (chunkIndex_agrees L h) fun idx => ?_
  have grid := interleave_agrees (W := Decode.placeOut (·.saturated) fun dst t =>
      NativeOutput.writeTile L h.siz reduce t.layout t.coding dst t.sources)
    (readM_agrees L h data idx) (fun y => tile_agrees L h data reduce y.1 y.2)
    (List.range (numTiles h.siz)) (0, 0) (initial, 0)
  have all := Agrees.bind grid fun q =>
    .pure (⟨h, reduce, q.2.1.map .native, q.2.2⟩ : CodestreamImage)
  refine cast ?_ all
  congr 1
  funext r
  show _ = ((Lenient.tiles L h data reduce idx initial r >>= _) : Except Error _)
  rw [tiles_interleave]
  have e1 : readStep L h data idx =
      fun s t => readM L h data idx s t {} >>= fun x => .ok ((x.1.1, x.2), x.1.2) := by
    funext s t; exact readStep_eq ..
  rw [e1]
  simp only [Bind.bind, StateT.bind, Except.bind]
  have e2 : commit L h reduce = fun (b : (Array NativeOutput.OutputComponent × Nat) × Report)
      (out : Decode.CenteredTile × Report) =>
      Decode.placeOut (·.saturated) (fun dst t =>
        NativeOutput.writeTile L h.siz reduce t.layout t.coding dst t.sources) b.1 out.1 >>=
        fun q => .ok (q, b.2.append out.2) := by
    funext b out; rfl
  rw [e2]
  simp only [Bind.bind, Except.bind]
  cases Parallel.interleave _ _ _ _ _ <;> rfl

/-! ## S5 for the entry point -/

/-- `decodeCodestreamLenient` in the terms of `Agrees`. -/
private theorem entry (L : Limits) (data : ByteArray) (reduce : Nat) :
    ∃ m : LM CodestreamImage, Agrees (decodeCodestream L data reduce) m ∧
      decodeCodestreamLenient L data reduce = (m {} >>= fun x => .ok ⟨x.1, x.2⟩) := by
  refine ⟨_, .bind (.lift _) fun _ => .bind (parseHeader_agrees L data) fun h =>
    nativeFromHeader_agrees L h data reduce, ?_⟩
  unfold decodeCodestreamLenient
  simp only [Bind.bind, StateT.bind, Except.bind]
  cases L.check Decode.loc .decompLevels reduce with
  | error => rfl
  | ok =>
    show _ = _
    simp only [liftM, monadLift, MonadLift.monadLift, StateT.lift, Bind.bind, Except.bind, Pure.pure,
      Except.pure]
    cases Lenient.parseHeader L data {} <;> rfl

/-- **S5, conservativity.** Whatever strict decoding accepts, lenient decoding accepts with the
same image and an empty report. -/
theorem lenient_of_strict {L : Limits} {data : ByteArray} {reduce : Nat} {img : CodestreamImage}
    (ok : decodeCodestream L data reduce = .ok img) :
    decodeCodestreamLenient L data reduce = .ok ⟨img, {}⟩ := by
  obtain ⟨m, a, e⟩ := entry L data reduce
  rw [e, a.ok img {} ok]; rfl

/-- **S5, visible failure.** An empty report means that strict decoding returns this image. -/
theorem strict_of_clean {L : Limits} {data : ByteArray} {reduce : Nat} {out : LenientImage}
    (ok : decodeCodestreamLenient L data reduce = .ok out) (clean : out.damage.clean = true) :
    decodeCodestream L data reduce = .ok out.image := by
  obtain ⟨m, a, e⟩ := entry L data reduce
  rw [e] at ok
  cases hm : m {} with
  | error => rw [hm] at ok; cases ok
  | ok x =>
    rw [hm] at ok; cases ok
    exact a.clean x.1 {} x.2 hm (by simpa [Report.clean] using clean)

/-- When strict decoding fails, a lenient result always reports damage. -/
theorem damaged_of_strict_error {L : Limits} {data : ByteArray} {reduce : Nat} {e : Error}
    {out : LenientImage} (failed : decodeCodestream L data reduce = .error e)
    (ok : decodeCodestreamLenient L data reduce = .ok out) : out.damage.clean = false := by
  cases hc : out.damage.clean with
  | false => rfl
  | true => rw [strict_of_clean ok hc] at failed; cases failed

/-- **S5, limits stay fatal.** If strict decoding exceeds a limit, lenient decoding fails. -/
theorem lenient_limit {L : Limits} {data : ByteArray} {reduce : Nat} {e : Error}
    (failed : decodeCodestream L data reduce = .error e) (limit : e.isLimit = true) :
    ∃ e', decodeCodestreamLenient L data reduce = .error e' := by
  obtain ⟨m, a, eq⟩ := entry L data reduce
  obtain ⟨e', h⟩ := a.limit e {} failed limit
  exact ⟨e', by rw [eq, h]; rfl⟩

/-- The report stores at most `maxRegions` regions; `total` counts all of them. -/
theorem report_bounded (r : Report) : r.regions.size ≤ maxRegions ∧ r.regions.size ≤ r.total := by
  have := r.bounded; omega

end JPEG2000.Spec.Lenient
