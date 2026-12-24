import JPEG2000.Parallel

/-!
# Producer steps of the sliding tile window (Plan.md §§4 S3, 6; T.800 B.9–B.12)

`Parallel.slideLaunches` counts the tiles whose packets were read and whose reconstruction was
launched. The Tier-2 producer can also stop on a tile whose packets are rejected; that tile
costs packet work but launches nothing. `slideAttempts` counts both, so that the serial packet
traces of `Spec.Resources` can price every tile the compiled read-ahead touches.
-/

namespace JPEG2000.Spec.Parallel

open JPEG2000.Parallel

variable {α β δ ε σ τ : Type}

/-- One for a producer that has failed, zero otherwise. -/
def failed (e : Option ε) : Nat := e.isSome.toNat

/-- Producer steps of the serial loop, the rejected step or placement included. -/
def serialAttempts (prod : σ → α → Except ε (β × σ)) (cons : τ → β → Except ε τ) :
    List α → σ → τ → Nat
  | [], _, _ => 0
  | x :: xs, a, b => match prod a x with
    | .error _ => 1
    | .ok (y, a') => match cons b y with
      | .error _ => 1
      | .ok b' => serialAttempts prod cons xs a' b' + 1

/-- Producer steps when no placement fails: all items up to the first rejected one. -/
def producerAttempts (prod : σ → α → Except ε (β × σ)) : List α → σ → Nat
  | [], _ => 0
  | x :: xs, a => match prod a x with
    | .error _ => 1
    | .ok (_, a') => producerAttempts prod xs a' + 1

/-- The producer never steps past the end of its input. -/
theorem producerAttempts_le (prod : σ → α → Except ε (β × σ)) (xs : List α) (a : σ) :
    producerAttempts prod xs a ≤ xs.length := by
  fun_induction producerAttempts prod xs a <;> simp_all

private theorem fill_measure (prod : σ → α → Except ε (β × σ)) (launch : β → δ) (n : Nat)
    (todo : List α) (a : σ) (q : List δ) :
    2 * (fill prod launch n todo a q).1.length + (fill prod launch n todo a q).2.2.1.length ≤
      2 * todo.length + q.length := by
  fun_induction fill prod launch n todo a q <;> simp_all <;> omega

private theorem topUp_measure (w : Nat) (prod : σ → α → Except ε (β × σ)) (launch : β → δ)
    (todo : List α) (a : σ) (q : List δ) (e : Option ε) :
    2 * (topUp w prod launch todo a q e).1.length + (topUp w prod launch todo a q e).2.2.1.length ≤
      2 * todo.length + q.length := by
  unfold topUp
  split
  · exact fill_measure ..
  · simp

/-- Producer steps of `Parallel.slideTiles` from a state on, the queue included. The recursion
is that of `slideTiles`; when a placement fails, every queued tile and a rejected producer step
have already been paid for. -/
def slideAttempts (w : Nat) (prod : σ → α → Except ε (β × σ)) (launch : β → δ)
    (consume : τ → δ → Except ε τ) (todo : List α) (a : σ) (q : List δ) (e : Option ε) (b : τ) : Nat :=
  match _hr : topUp w prod launch todo a q e with
  | (_, _, [], e') => failed e'
  | (todo', a', d :: q', e') => match consume b d with
    | .error _ => q'.length + 1 + failed e'
    | .ok b => slideAttempts w prod launch consume todo' a' q' e' b + 1
termination_by 2 * todo.length + q.length
decreasing_by
  have := topUp_measure w prod launch todo a q e
  simp only [_hr, List.length_cons] at this
  omega

/-- Serial steps still due from a window state. -/
private def rest (prod : σ → α → Except ε (β × σ)) (consume : τ → δ → Except ε τ)
    (cons : τ → β → Except ε τ) (todo : List α) (a : σ) (e : Option ε) : List δ → τ → Nat
  | [], b => match e with
    | some _ => 1
    | none => serialAttempts prod cons todo a b
  | d :: q, b => match consume b d with
    | .error _ => 1
    | .ok b => rest prod consume cons todo a e q b + 1

private theorem rest_failed (prod : σ → α → Except ε (β × σ)) (consume : τ → δ → Except ε τ)
    (cons : τ → β → Except ε τ) (xs ys : List α) (a : σ) (e : ε) (q : List δ) (b : τ) :
    rest prod consume cons xs a (some e) q b = rest prod consume cons ys a (some e) q b := by
  induction q generalizing b with
  | nil => rfl
  | cons d q ih => simp only [rest, ih]

private theorem rest_fill (prod : σ → α → Except ε (β × σ)) (launch : β → δ)
    (consume : τ → δ → Except ε τ) (cons : τ → β → Except ε τ)
    (hc : ∀ b y, consume b (launch y) = cons b y) (n : Nat) (todo : List α) (a : σ) (q : List δ)
    (b : τ) :
    let r := fill prod launch n todo a q
    rest prod consume cons r.1 r.2.1 r.2.2.2 r.2.2.1 b = rest prod consume cons todo a none q b := by
  fun_induction fill prod launch n todo a q with
  | case1 => rfl
  | case2 => rfl
  | case3 n x xs a q e h =>
    dsimp only
    induction q generalizing b with
    | nil => simp [rest, serialAttempts, h]
    | cons d q ih => simp only [rest, ih]
  | case4 n x xs a q y a' h ih =>
    refine Eq.trans ih ?_
    clear ih
    induction q generalizing b with
    | nil => simp only [List.nil_append, rest, serialAttempts, h, hc]
    | cons d q ih => simp only [List.cons_append, rest, ih]

private theorem fill_slots (prod : σ → α → Except ε (β × σ)) (launch : β → δ) (n : Nat)
    (todo : List α) (a : σ) (q : List δ) :
    let r := fill prod launch n todo a q
    r.2.2.1.length + failed r.2.2.2 ≤ q.length + n := by
  fun_induction fill prod launch n todo a q <;> simp_all [failed] <;> omega

private theorem topUp_slots (w : Nat) (prod : σ → α → Except ε (β × σ)) (launch : β → δ)
    (todo : List α) (a : σ) (q : List δ) (e : Option ε) (h : q.length + failed e ≤ w) :
    (topUp w prod launch todo a q e).2.2.1.length + failed (topUp w prod launch todo a q e).2.2.2 ≤ w := by
  unfold topUp
  split
  · have := fill_slots prod launch (w - q.length) todo a q
    dsimp only at this
    omega
  · exact h

private theorem slide_rest (w : Nat) (prod : σ → α → Except ε (β × σ)) (launch : β → δ)
    (consume : τ → δ → Except ε τ) (cons : τ → β → Except ε τ)
    (hc : ∀ b y, consume b (launch y) = cons b y) (todo : List α) (a : σ) (q : List δ)
    (e : Option ε) (b : τ) (h : q.length + failed e ≤ w) :
    slideAttempts w prod launch consume todo a q e b ≤
      rest prod consume cons todo a e q b + (w - 1) := by
  have same : (let r := topUp w prod launch todo a q e
      rest prod consume cons r.1 r.2.1 r.2.2.2 r.2.2.1 b) = rest prod consume cons todo a e q b := by
    cases e with
    | none => exact rest_fill prod launch consume cons hc _ todo a q b
    | some e => exact rest_failed prod consume cons _ _ a e q b
  have slots := topUp_slots w prod launch todo a q e h
  rw [slideAttempts, ← same]
  split
  · rename_i e' hr
    simp only [hr]
    cases e' <;> simp [failed, rest]
  · rename_i todo' a' d q' e' hr
    have lt : 2 * todo'.length + q'.length < 2 * todo.length + q.length := by
      have := topUp_measure w prod launch todo a q e
      simp only [hr, List.length_cons] at this
      omega
    simp only [hr, List.length_cons] at slots
    simp only [hr, rest]
    cases consume b d with
    | error e => dsimp only; omega
    | ok b =>
      have := slide_rest w prod launch consume cons hc todo' a' q' e' b (by omega)
      dsimp only
      omega
termination_by 2 * todo.length + q.length

/-- Read-ahead in producer steps: at most `w - 1` tiles more than the serial loop have their
packets read, a tile with rejected packets included. -/
theorem slideAttempts_le (w : Nat) (prod : σ → α → Except ε (β × σ)) (launch : β → δ)
    (consume : τ → δ → Except ε τ) (cons : τ → β → Except ε τ)
    (hc : ∀ b y, consume b (launch y) = cons b y) (xs : List α) (a : σ) (b : τ) :
    slideAttempts w prod launch consume xs a [] none b ≤ serialAttempts prod cons xs a b + (w - 1) :=
  slide_rest w prod launch consume cons hc xs a [] none b (Nat.zero_le _)

private def due (prod : σ → α → Except ε (β × σ)) (todo : List α) (a : σ) : Option ε → Nat
  | some _ => 1
  | none => producerAttempts prod todo a

private theorem fill_due (prod : σ → α → Except ε (β × σ)) (launch : β → δ) (n : Nat)
    (todo : List α) (a : σ) (q : List δ) :
    let r := fill prod launch n todo a q
    r.2.2.1.length + due prod r.1 r.2.1 r.2.2.2 = q.length + producerAttempts prod todo a := by
  fun_induction fill prod launch n todo a q <;>
    simp_all [due, producerAttempts] <;> omega

private theorem slide_due (w : Nat) (prod : σ → α → Except ε (β × σ)) (launch : β → δ)
    (consume : τ → δ → Except ε τ) (todo : List α) (a : σ) (q : List δ) (e : Option ε) (b : τ) :
    slideAttempts w prod launch consume todo a q e b ≤ q.length + due prod todo a e := by
  have same : (topUp w prod launch todo a q e).2.2.1.length + due prod (topUp w prod launch todo a q e).1
      (topUp w prod launch todo a q e).2.1 (topUp w prod launch todo a q e).2.2.2 =
      q.length + due prod todo a e := by
    cases e with
    | none => exact fill_due prod launch _ todo a q
    | some e => rfl
  rw [slideAttempts, ← same]
  split
  · rename_i e' hr
    simp only [hr]
    cases e' <;> simp [failed, due]
  · rename_i todo' a' d q' e' hr
    have lt : 2 * todo'.length + q'.length < 2 * todo.length + q.length := by
      have := topUp_measure w prod launch todo a q e
      simp only [hr, List.length_cons] at this
      omega
    simp only [hr, List.length_cons]
    cases consume b d with
    | error => cases e' <;> simp [failed, due]
    | ok b =>
      have := slide_due w prod launch consume todo' a' q' e' b
      dsimp only
      omega
termination_by 2 * todo.length + q.length

/-- Every step of the sliding window is one of the steps the producer makes on its own: tiles
are read in grid order, once each, and never past the producer's first error. -/
theorem slideAttempts_producer (w : Nat) (prod : σ → α → Except ε (β × σ)) (launch : β → δ)
    (consume : τ → δ → Except ε τ) (xs : List α) (a : σ) (b : τ) :
    slideAttempts w prod launch consume xs a [] none b ≤ producerAttempts prod xs a := by
  simpa [due] using slide_due w prod launch consume xs a [] none b

/-- The serial loop makes a prefix of the producer's steps. -/
theorem serialAttempts_producer (prod : σ → α → Except ε (β × σ)) (cons : τ → β → Except ε τ)
    (xs : List α) (a : σ) (b : τ) : serialAttempts prod cons xs a b ≤ producerAttempts prod xs a := by
  fun_induction serialAttempts prod cons xs a b <;> simp_all [producerAttempts]

/-- With a consumer that never fails, the serial loop makes every producer step. -/
theorem producerAttempts_eq (prod : σ → α → Except ε (β × σ)) (cons : τ → β → Except ε τ)
    (total : ∀ b y, ∃ b', cons b y = .ok b') (xs : List α) (a : σ) (b : τ) :
    producerAttempts prod xs a = serialAttempts prod cons xs a b := by
  induction xs generalizing a b with
  | nil => rfl
  | cons x xs ih =>
    simp only [producerAttempts, serialAttempts]
    cases prod a x with
    | error => rfl
    | ok p =>
      obtain ⟨y, a'⟩ := p
      obtain ⟨b', ok⟩ := total b y
      simp only [ok, ih a' b']

private theorem rest_slide (w : Nat) (pos : 0 < w) (prod : σ → α → Except ε (β × σ)) (launch : β → δ)
    (consume : τ → δ → Except ε τ) (cons : τ → β → Except ε τ)
    (hc : ∀ b y, consume b (launch y) = cons b y) (todo : List α) (a : σ) (q : List δ)
    (e : Option ε) (b : τ) :
    rest prod consume cons todo a e q b ≤ slideAttempts w prod launch consume todo a q e b := by
  have same : (let r := topUp w prod launch todo a q e
      rest prod consume cons r.1 r.2.1 r.2.2.2 r.2.2.1 b) = rest prod consume cons todo a e q b := by
    cases e with
    | none => exact rest_fill prod launch consume cons hc _ todo a q b
    | some e => exact rest_failed prod consume cons _ _ a e q b
  have grow : ∀ n todo a q, q ≠ [] → (fill prod launch n todo a q).2.2.1 ≠ [] := by
    intro n todo a q h
    fun_induction fill prod launch n todo a q <;> simp_all
  have stop : (topUp w prod launch todo a q e).2.2.1 = [] → (topUp w prod launch todo a q e).2.2.2 = none →
      (topUp w prod launch todo a q e).1 = [] := by
    cases e with
    | some e => intro _ h; cases h
    | none =>
      intro h _
      simp only [topUp] at h ⊢
      cases q with
      | cons d q => exact absurd h (grow _ _ _ _ (by simp))
      | nil =>
        obtain ⟨m, rfl⟩ : ∃ m, w = m + 1 := ⟨w - 1, by omega⟩
        cases todo with
        | nil => rfl
        | cons x xs =>
          simp only [List.length_nil, Nat.sub_zero, fill] at h ⊢
          split at h
          · rfl
          · exact absurd h (grow _ _ _ _ (by simp))
  rw [slideAttempts, ← same]
  split
  · rename_i t' a' e' hr
    simp only [hr] at stop ⊢
    cases e' with
    | some e => simp [failed, rest]
    | none => simp [stop, rest, serialAttempts]
  · rename_i todo' a' d q' e' hr
    have lt : 2 * todo'.length + q'.length < 2 * todo.length + q.length := by
      have := topUp_measure w prod launch todo a q e
      simp only [hr, List.length_cons] at this
      omega
    simp only [hr, rest]
    cases consume b d with
    | error e => dsimp only; omega
    | ok b => exact Nat.succ_le_succ (rest_slide w pos prod launch consume cons hc todo' a' q' e' b)
termination_by 2 * todo.length + q.length

/-- The window makes at least the serial steps, so the excess over them is the read-ahead. -/
theorem serial_le_slideAttempts (w : Nat) (pos : 0 < w) (prod : σ → α → Except ε (β × σ))
    (launch : β → δ) (consume : τ → δ → Except ε τ) (cons : τ → β → Except ε τ)
    (hc : ∀ b y, consume b (launch y) = cons b y) (xs : List α) (a : σ) (b : τ) :
    serialAttempts prod cons xs a b ≤ slideAttempts w prod launch consume xs a [] none b :=
  rest_slide w pos prod launch consume cons hc xs a [] none b

end JPEG2000.Spec.Parallel
