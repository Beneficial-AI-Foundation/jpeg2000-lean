import Spec.NativeResources

/-!
# The palette area is known before any channel (Plan.md §§3–4, 7, S3; T.800 I.5.3.4–5)

`applyMapping` checks the total index area of all palette channels before it builds
formats, lookup columns or rasters. `runningMapping` is the same fold without that check:
it finds an excess only at the first channel over the limit, after building all channels
before it. Both accept the same inputs with the same channels (`applyMapping_ok_iff`), and an
excess is refused with the exact total (`applyMapping_refused`).
-/

namespace JPEG2000.Spec.ColorResources

open JPEG2000 JPEG2000.Color

/-- Index samples charged for one source: its component's grid for a palette source. -/
def sourceArea (cs : Array Color.Channel) : Source → Nat
  | .direct _ => 0
  | .palette i _ =>
    match cs[i]? with
    | some c => c.plane.width * c.plane.height
    | none => 0

/-- The checked total is the sum over the sources. -/
theorem paletteArea_eq (m : Mapping) (cs : Array Color.Channel) :
    paletteArea m cs = (m.sources.toList.map (sourceArea cs)).sum := by
  unfold paletteArea
  rw [← Array.foldl_toList]
  have go (ss : List Source) (n : Nat) :
      ss.foldl (fun total src =>
        match src with
        | .direct _ => total
        | .palette c _ =>
          match cs[c]? with
          | some ch => total + ch.plane.width * ch.plane.height
          | none => total) n = n + (ss.map (sourceArea cs)).sum := by
    induction ss generalizing n with
    | nil => rfl
    | cons s ss ih =>
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, ← Nat.add_assoc]
      congr 1
      cases s with
      | direct => rfl
      | palette i col =>
        simp only [sourceArea]
        split <;> rfl
  exact (go m.sources.toList 0).trans (Nat.zero_add _)

/-- A common bound on the component areas bounds the total. -/
theorem paletteArea_le {m : Mapping} {cs : Array Color.Channel} {a : Nat}
    (areas : ∀ c ∈ cs, c.plane.width * c.plane.height ≤ a) :
    paletteArea m cs ≤ m.sources.size * a := by
  rw [paletteArea_eq, ← Array.length_toList]
  induction m.sources.toList with
  | nil => simp
  | cons s ss ih =>
    have head : sourceArea cs s ≤ a := by
      unfold sourceArea
      split
      · exact Nat.zero_le _
      · split
        · exact areas _ (Array.mem_of_getElem? ‹_›)
        · exact Nat.zero_le _
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- The channel fold behind the source-count check alone. -/
def runningMapping (L : Limits) (m : Mapping) (cs : Array Color.Channel) :
    Except Error (Array Color.Channel) := do
  L.check (.at .color) .components m.sources.size
  let (out, _) ← (m.sources.zip (m.formats (cs.map (·.format)))).foldlM
    (init := ((#[] : Array Color.Channel), 0)) (mapSource L m cs)
  return out

private theorem step_area {L : Limits} {m : Mapping} {cs : Array Color.Channel}
    {st next : Array Color.Channel × Nat} {e : Source × Format}
    (hn : st.2 ≤ L.maxWorkSamples) (ok : mapSource L m cs st e = .ok next) :
    next.2 = st.2 + sourceArea cs e.1 ∧ next.2 ≤ L.maxWorkSamples := by
  obtain ⟨acc, n⟩ := st
  obtain ⟨s, f⟩ := e
  cases s with
  | direct =>
    simp only [mapSource] at ok
    split at ok <;> cases ok
    exact ⟨rfl, hn⟩
  | palette =>
    simp only [mapSource] at ok
    split at ok <;> try contradiction
    rename_i c hc
    split at ok <;> try contradiction
    obtain ⟨_, hw, ok⟩ := Tier2Equiv.bind_ok ok
    obtain ⟨_, _, ok⟩ := Tier2Equiv.bind_ok ok
    split at ok <;> (try split at ok)
    all_goals first | (obtain ⟨_, _, ok⟩ := Tier2Equiv.bind_ok ok; cases ok) | cases ok
    all_goals exact ⟨by simp only [sourceArea, hc], (Limits.check_eq_ok_iff ..).mp hw⟩

/-- The running total of a successful fold ends at the total known beforehand. -/
theorem runningMapping_area {L : Limits} {m : Mapping} {cs out : Array Color.Channel}
    (ok : runningMapping L m cs = .ok out) : paletteArea m cs ≤ L.maxWorkSamples := by
  unfold runningMapping at ok
  obtain ⟨_, _, ok⟩ := Tier2Equiv.bind_ok ok
  obtain ⟨last, fold, _⟩ := Tier2Equiv.bind_ok ok
  rw [← Array.foldlM_toList] at fold
  have go (es : List (Source × Format)) (st : Array Color.Channel × Nat)
      (hn : st.2 ≤ L.maxWorkSamples) (h : es.foldlM (mapSource L m cs) st = .ok last) :
      st.2 + ((es.map Prod.fst).map (sourceArea cs)).sum ≤ L.maxWorkSamples := by
    induction es generalizing st with
    | nil => simpa using hn
    | cons e es ih =>
      rw [List.foldlM_cons] at h
      obtain ⟨next, step, tail⟩ := Tier2Equiv.bind_ok h
      obtain ⟨eq, cap⟩ := step_area hn step
      have := ih next cap tail
      simp only [List.map_cons, List.sum_cons]
      omega
  have total := go _ (#[], 0) (Nat.zero_le _) fold
  rw [Array.toList_zip, List.map_fst_zip (by simp [Mapping.formats]), Nat.zero_add] at total
  rwa [paletteArea_eq]

/-- With the total in bounds the early check changes nothing, errors included. -/
theorem applyMapping_eq_running {L : Limits} {m : Mapping} {cs : Array Color.Channel}
    (h : paletteArea m cs ≤ L.maxWorkSamples) : applyMapping L m cs = runningMapping L m cs := by
  have ck : L.check (.at .color) .workSamples (paletteArea m cs) = .ok () :=
    (Limits.check_eq_ok_iff ..).2 h
  unfold applyMapping runningMapping
  simp only [ck, bind, Except.bind]

/-- With an admitted source count, a total over the limit is refused with that total. -/
theorem applyMapping_refused {L : Limits} {m : Mapping} {cs : Array Color.Channel}
    (count : m.sources.size ≤ L.maxComponents) (over : L.maxWorkSamples < paletteArea m cs) :
    applyMapping L m cs =
      .error (.limitExceeded (.at .color) .workSamples (paletteArea m cs) L.maxWorkSamples) := by
  have ck : L.check (.at .color) .components m.sources.size = .ok () :=
    (Limits.check_eq_ok_iff ..).2 count
  unfold applyMapping
  simp only [ck, bind, Except.bind]
  simp [Limits.check, Limits.checkLe, Limits.bound, Nat.not_le.mpr over]

/-- The early check accepts exactly the mappings the running check accepts, with the same
channels. -/
theorem applyMapping_ok_iff {L : Limits} {m : Mapping} {cs out : Array Color.Channel} :
    applyMapping L m cs = .ok out ↔ runningMapping L m cs = .ok out := by
  by_cases h : paletteArea m cs ≤ L.maxWorkSamples
  · rw [applyMapping_eq_running h]
  · constructor
    · intro ok
      unfold applyMapping at ok
      obtain ⟨_, _, ok⟩ := Tier2Equiv.bind_ok ok
      obtain ⟨_, area, _⟩ := Tier2Equiv.bind_ok ok
      exact absurd ((Limits.check_eq_ok_iff ..).mp area) h
    · exact fun ok => absurd (runningMapping_area ok) h

end JPEG2000.Spec.ColorResources
