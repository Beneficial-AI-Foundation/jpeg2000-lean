import JPEG2000.LenientImage
import Spec.LenientLocal
import Spec.ColorResources.Views

/-!
# The lenient display decoder is conservative over `decode`
(Plan.md §4 theorem S5, §12 "lenient is conservative"; T.800 Annex I)

`decodeLenient` and `decode` run the same `Image.display` on the planes of the codestream, so
the theorems of `Spec/Lenient.lean` carry over. `decodeLenient_output` bounds the
output for every input, damaged or not.
-/

namespace JPEG2000.Spec.Lenient

open JPEG2000.Lenient Header

private theorem bind_ok {α β : Type} {x : Except Error α} {f : α → Except Error β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- When the codestream decodes strictly, the two display decoders give the same image or the
same error, and the report is empty. -/
theorem decodeLenient_of_codestream {L : Limits} {data : ByteArray} {opts : DecodeOptions}
    {d : CodestreamImage} (ok : decodeCodestream L data opts.reduce = .ok d) :
    decodeLenient L data opts = (decode L data opts >>= fun img => .ok ⟨img, {}⟩) := by
  rw [decode_eq_display, ok]
  unfold decodeLenient
  rw [lenient_of_strict ok]
  rfl

/-- **S5, conservativity, for display.** Whatever `decode` accepts, `decodeLenient` accepts with
the same image and an empty report. -/
theorem decodeLenient_of_strict {L : Limits} {data : ByteArray} {opts : DecodeOptions} {img : Image}
    (ok : decode L data opts = .ok img) : decodeLenient L data opts = .ok ⟨img, {}⟩ := by
  have full := ok
  rw [decode_eq_display] at ok
  obtain ⟨d, hd, _⟩ := bind_ok ok
  rw [decodeLenient_of_codestream hd, full]
  rfl

/-- **S5, visible failure, for display.** An empty report means that `decode` returns this image. -/
theorem decode_of_clean {L : Limits} {data : ByteArray} {opts : DecodeOptions} {out : LenientDisplay}
    (ok : decodeLenient L data opts = .ok out) (clean : out.damage.clean = true) :
    decode L data opts = .ok out.image := by
  unfold decodeLenient at ok
  obtain ⟨cs, hc, ok⟩ := bind_ok ok
  obtain ⟨img, hi, ok⟩ := bind_ok ok
  cases ok
  rw [decode_eq_display, strict_of_clean hc clean]
  exact hi

/-- When `decode` fails, a lenient display image always reports damage. -/
theorem decodeLenient_damaged {L : Limits} {data : ByteArray} {opts : DecodeOptions} {e : Error}
    {out : LenientDisplay} (failed : decode L data opts = .error e)
    (ok : decodeLenient L data opts = .ok out) : out.damage.clean = false := by
  cases hc : out.damage.clean with
  | false => rfl
  | true => rw [decode_of_clean ok hc] at failed; cases failed

/-- **S5, display errors stay fatal.** If the codestream decodes strictly, every error of a JP2 box
or colour stage is the error of lenient decoding. -/
theorem decodeLenient_display_error {L : Limits} {data : ByteArray} {opts : DecodeOptions}
    {d : CodestreamImage} {e : Error} (ok : decodeCodestream L data opts.reduce = .ok d)
    (failed : decode L data opts = .error e) : decodeLenient L data opts = .error e := by
  rw [decodeLenient_of_codestream ok, failed]
  rfl

/-- **S5, limits stay fatal, for display.** If `decode` exceeds a limit, `decodeLenient` fails. -/
theorem decodeLenient_limit {L : Limits} {data : ByteArray} {opts : DecodeOptions} {e : Error}
    (failed : decode L data opts = .error e) (limit : e.isLimit = true) :
    ∃ e', decodeLenient L data opts = .error e' := by
  cases hd : decodeCodestream L data opts.reduce with
  | ok d => exact ⟨e, decodeLenient_display_error hd failed⟩
  | error e₀ =>
    rw [decode_eq_display, hd] at failed
    cases failed
    obtain ⟨e', h⟩ := lenient_limit hd limit
    exact ⟨e', by unfold decodeLenient; rw [h]; rfl⟩

/-! ## Output bounds -/

private theorem picked {cs : Array Channel} {i : Nat} {c : Channel}
    (ok : Image.pick cs i = .ok c) : c ∈ cs := by
  unfold Image.pick at ok
  split at ok <;> cases ok
  exact Array.mem_of_getElem? (by assumption)

private theorem picked_all {cs out : Array Channel} {ids : Array Nat}
    (ok : ids.mapM (Image.pick cs) = .ok out) : ∀ c ∈ out, c ∈ cs := fun c hc =>
  Tier2Equiv.arrayMapM_inv (· ∈ cs) _ (fun _ _ h => picked h) _ _ ok c (Array.mem_def.mp hc)

private theorem picked_map {cs : Array Channel} {i : Nat} {o : Option Channel}
    (ok : some <$> Image.pick cs i = .ok o) : ∀ c, o = some c → c ∈ cs := by
  cases h : Image.pick cs i with
  | error => rw [h] at ok; cases ok
  | ok a => rw [h] at ok; cases ok; intro c e; cases e; exact picked h

private theorem fullPlanes_within {L : Limits} {r : Rect} {q : Color.ColourSpace × Array Color.Channel}
    {p : Color.ColourSpace × Array Channel} (ok : Image.fullPlanes L r q = .ok p) :
    Resources.upCells r.width r.height q.2 ≤ L.maxWorkSamples ∧
      q.2.mapM (Resources.upsampleChannel r.x0 r.y0 r.width r.height) = .ok p.2 ∧
      Resources.channelBytes r.width r.height p.2 ≤ L.maxDecodedBytes := by
  unfold Image.fullPlanes at ok
  obtain ⟨_, hw, ok⟩ := bind_ok ok
  obtain ⟨_, hb, ok⟩ := bind_ok ok
  obtain ⟨full, hf, ok⟩ := bind_ok ok
  cases ok
  have up := (Limits.check_eq_ok_iff ..).mp hw
  rw [Resources.array_foldl_sum _ (fun c => if Image.atFullRes r.width r.height c = true then 0
    else r.width * r.height) (fun a c => by split <;> simp)] at up
  have bytes := (Limits.check_eq_ok_iff ..).mp hb
  rw [Resources.array_foldl_sum _ (fun c : Color.Channel =>
    r.width * r.height * bytesPerSample c.format.depth) (fun _ _ => rfl)] at bytes
  exact ⟨up, hf, (ColorResources.replication_resources hf).2.2.2.1 ▸ bytes⟩

private theorem full_dims {ox oy w h : Nat} {cs : Array Color.Channel} {full : Array Channel}
    (ok : cs.mapM (Resources.upsampleChannel ox oy w h) = .ok full) :
    ∀ c ∈ full, c.plane.width = w ∧ c.plane.height = h := fun c hc =>
  Tier2Equiv.arrayMapM_inv (fun c : Channel => c.plane.width = w ∧ c.plane.height = h) _
    (fun _ _ e => by
      obtain ⟨p, hp, e⟩ := bind_ok e
      cases e
      exact Resources.upsample_dims hp) _ _ ok c (Array.mem_def.mp hc)

private theorem extract_size (data : ByteArray) (i n : Nat) :
    (data.extract i (i + n)).size ≤ data.size := by
  rw [ByteArray.size_extract]; omega

/-- The display stages keep the image within the limits, for any planes. -/
theorem display_within {L : Limits} {data : ByteArray} {opts : DecodeOptions} {d : CodestreamImage}
    {img : Image} (ok : Image.display L data opts d = .ok img) :
    img.decoded = d ∧ Resources.ImageWithin L img ∧
      ∀ profile, img.iccProfile = some profile → profile.size ≤ data.size := by
  unfold Image.display at ok
  obtain ⟨info, _, ok⟩ := bind_ok ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨p, hp, ok⟩ := bind_ok ok
  have planes : (Image.imageArea opts d).width * (Image.imageArea opts d).height ≤ L.maxImageArea ∧
      ∃ q, Image.fullPlanes L (Image.imageArea opts d) q = .ok p := by
    unfold Image.displayPlanes at hp
    obtain ⟨chans, _, hp⟩ := bind_ok hp
    obtain ⟨_, ha, hp⟩ := bind_ok hp
    refine ⟨(Limits.check_eq_ok_iff ..).mp ha, ?_⟩
    dsimp only at hp
    split at hp
    · obtain ⟨q, _, hp⟩ := bind_ok hp
      exact ⟨q, hp⟩
    · exact ⟨_, hp⟩
  obtain ⟨area, q, hq⟩ := planes
  obtain ⟨up, full, bytes⟩ := fullPlanes_within hq
  unfold Image.compose at ok
  obtain ⟨channels, hc, ok⟩ := bind_ok ok
  have icc : ∀ profile, (match info.space with
      | .icc pr => some (data.extract pr.start (pr.start + pr.len))
      | _ => none) = some profile → profile.size ≤ data.size := by
    intro profile h
    split at h <;> cases h
    exact extract_size ..
  dsimp only at ok
  split at ok
  · obtain ⟨alpha, hal, ok⟩ := bind_ok ok
    obtain ⟨other, ho, ok⟩ := bind_ok ok
    cases ok
    refine ⟨rfl, ⟨area, q.2, p.2, up, full, bytes, full_dims full, picked_all hc, ?_,
      picked_all ho⟩, icc⟩
    exact picked_map hal
  · obtain ⟨alpha, hal, ok⟩ := bind_ok ok
    obtain ⟨other, ho, ok⟩ := bind_ok ok
    cases hal
    cases ok
    exact ⟨rfl, ⟨area, q.2, p.2, up, full, bytes, full_dims full, picked_all hc, by simp,
      picked_all ho⟩, icc⟩

/-- **The output of `decodeLenient` stays within the limits**, damaged or not: the display image as
for `decode` (`Resources.ImageWithin`), and the retained component planes, which have the grids
and formats of the header. -/
theorem decodeLenient_output {L : Limits} {data : ByteArray} {opts : DecodeOptions}
    {out : LenientDisplay} (ok : decodeLenient L data opts = .ok out) :
    let grids := NativeOutput.layout out.image.decoded.header.siz opts.reduce
    decodeCodestreamLenient L data opts.reduce = .ok ⟨out.image.decoded, out.damage⟩ ∧
      Resources.ImageWithin L out.image ∧
      (∀ profile, out.image.iccProfile = some profile → profile.size ≤ data.size) ∧
      (∃ ds : Array NativeOutput.OutputComponent, out.image.decoded.comps = ds.map .native ∧
        (ds.map fun d => (d.rect, d.format)) = grids) ∧
      NativeOutput.cells grids ≤ L.maxWorkSamples ∧
      NativeOutput.decodedBytes grids ≤ L.maxDecodedBytes := by
  unfold decodeLenient at ok
  obtain ⟨cs, hc, ok⟩ := bind_ok ok
  obtain ⟨img, hi, ok⟩ := bind_ok ok
  cases ok
  obtain ⟨eq, within, icc⟩ := display_within hi
  obtain ⟨_, grids, work, bytes⟩ := lenient_output hc
  dsimp only
  rw [eq]
  exact ⟨hc, within, icc, grids, work, bytes⟩

end JPEG2000.Spec.Lenient
