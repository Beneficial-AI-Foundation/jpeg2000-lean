import Spec.ColorResources.DiagnosticImage

/-!
# Display totals are known before any channel (Plan.md §§3–4, 7, S3; T.800 Annex I)

The compiled `decode` (`decodeFast`) runs `Image.checkDisplay` on channel shapes before the
first palette lookup, sYCC conversion or replication. `decode_eq_fast` proves every result
and error unchanged. Here: the shapes are bounded by the component limit, a display refusal
already comes from the shapes, with the exact totals of `display_refusal`, and once the shapes
pass no limit can refuse the image.
-/

namespace JPEG2000.Spec.ColorResources.EarlyRefusal

open JPEG2000 JPEG2000.Color JPEG2000.Image

/-- One shape per source: `checkDisplay` passes over at most `maxComponents` records. -/
theorem shapes_size {L : Limits} {m : Mapping} {cs : Array Color.Channel} {out : Array Shape}
    (ok : mappingShapes L m cs = .ok out) :
    out.size = m.sources.size ∧ out.size ≤ L.maxComponents := by
  rw [← applyMapping_shape] at ok
  cases h : applyMapping L m cs with
  | error e => rw [h] at ok; cases ok
  | ok chans =>
    rw [h] at ok
    cases ok
    have cert := applyMapping_resources h
    obtain ⟨xs, eq, _, _, len, _⟩ := cert.trace
    have size := congrArg List.length eq
    simp only [List.length_map, Array.length_toList, len] at size
    rw [Array.size_map, ← size]
    exact ⟨rfl, cert.count⟩

/-- An error found from the shapes is the error of the public decoder. -/
theorem refused {L : Limits} {data : ByteArray} {opts : DecodeOptions} {d : CodestreamImage}
    {info : Info} {e : Error} (hd : decodeCodestream L data opts.reduce = .ok d)
    (hi : resolve L data (d.header.container.bind (·.header)) d.header.siz.components = .ok info)
    (bad : checkDisplay L opts d info = .error e) : JPEG2000.decode L data opts = .error e := by
  rw [decode_eq_fast]
  simp only [decodeFast, hd, hi, bad, bind, Except.bind]

private theorem picked {full : Array JPEG2000.Channel} {ids : Array Nat} {e : Error}
    (bad : ids.mapM (pick full) = .error e) :
    ∃ i : Nat, e = .malformed loc s!"channel {i} missing" := by
  rw [Array.mapM_eq_mapM_toList] at bad
  have go (l : List Nat) (h : l.mapM (pick full) = .error e) :
      ∃ i : Nat, e = .malformed loc s!"channel {i} missing" := by
    induction l with
    | nil => cases h
    | cons i l ih =>
      rw [List.mapM_cons] at h
      cases hp : pick full i with
      | error err =>
        rw [hp] at h
        cases h
        unfold pick at hp
        split at hp <;> cases hp
        exact ⟨i, rfl⟩
      | ok c =>
        cases ht : l.mapM (pick full) with
        | error err => rw [hp, ht] at h; cases h; exact ih ht
        | ok cs => rw [hp, ht] at h; cases h
  cases h : ids.toList.mapM (pick full) with
  | error err => rw [h] at bad; cases bad; exact go _ h
  | ok cs => rw [h] at bad; cases bad

/-- Once the shapes pass, only the selection of a missing channel can still fail: no limit is
checked late. -/
theorem passed {L : Limits} {data : ByteArray} {opts : DecodeOptions} {d : CodestreamImage}
    {info : Info} {e : Error} (hd : decodeCodestream L data opts.reduce = .ok d)
    (hi : resolve L data (d.header.container.bind (·.header)) d.header.siz.components = .ok info)
    (ok : checkDisplay L opts d info = .ok ()) (bad : JPEG2000.decode L data opts = .error e) :
    ∃ i : Nat, e = .malformed loc s!"channel {i} missing" := by
  rw [decode_eq_fast] at bad
  simp only [decodeFast, hd, hi, ok, bind, Except.bind] at bad
  rw [← checkDisplay_eq] at ok
  cases hp : displayPlanes L opts d info with
  | error err => rw [hp] at ok; cases ok
  | ok p =>
    simp only [hp, compose, bind, Except.bind] at bad
    cases hc : (selection opts d info).2.colours.mapM (pick p.2) with
    | error err => rw [hc] at bad; cases bad; exact picked hc
    | ok cols =>
      simp only [hc] at bad
      cases ha : (selection opts d info).2.alpha with
      | none =>
        simp only [ha, pure, Except.pure] at bad
        cases ho : (selection opts d info).2.other.mapM (pick p.2) with
        | error err => rw [ho] at bad; cases bad; exact picked ho
        | ok others => rw [ho] at bad; cases bad
      | some i =>
        simp only [ha] at bad
        cases hi : pick p.2 i with
        | error err =>
          rw [hi] at bad
          cases bad
          unfold pick at hi
          split at hi <;> cases hi
          exact ⟨i, rfl⟩
        | ok c =>
          simp only [hi, Functor.map, Except.map] at bad
          cases ho : (selection opts d info).2.other.mapM (pick p.2) with
          | error err => rw [ho] at bad; cases bad; exact picked ho
          | ok others => rw [ho] at bad; cases bad

/-- An excess of up-sampled cells or output bytes is refused from the shapes, with the exact
totals of the channels that `decode` would have built. -/
theorem early_refusal {L : Limits} {data : ByteArray} {opts : DecodeOptions} {r : Header.Rect}
    {cs : Array Color.Channel} (reached : DiagnosticImage.displayInputs L data opts = .ok (r, cs))
    (over : L.maxWorkSamples < DiagnosticImage.cells r cs ∨
      L.maxDecodedBytes < DiagnosticImage.byteCount r cs) :
    ∃ d info, decodeCodestream L data opts.reduce = .ok d ∧
      resolve L data (d.header.container.bind (·.header)) d.header.siz.components = .ok info ∧
      checkDisplay L opts d info = .error (if L.maxWorkSamples < DiagnosticImage.cells r cs then
        .limitExceeded loc .workSamples (DiagnosticImage.cells r cs) L.maxWorkSamples else
        .limitExceeded loc .decodedBytes (DiagnosticImage.byteCount r cs) L.maxDecodedBytes) := by
  have out := (DiagnosticImage.display_refusal reached).2.2 over
  unfold DiagnosticImage.displayInputs at reached
  obtain ⟨d, hd, reached⟩ := Tier2Equiv.bind_ok reached
  obtain ⟨info, hi, _⟩ := Tier2Equiv.bind_ok reached
  refine ⟨d, info, hd, hi, ?_⟩
  cases h : checkDisplay L opts d info with
  | error e => exact Except.error.inj ((refused hd hi h).symm.trans out) ▸ rfl
  | ok u =>
    obtain ⟨i, eq⟩ := passed hd hi h out
    split at eq <;> cases eq

end JPEG2000.Spec.ColorResources.EarlyRefusal
