import Spec.Resources.Compiled.Image
import Spec.Resources.PublicAPI

/-!
# S3 for the compiled public decoder (Plan.md §3 rule 3, §4 S3, §6; T.800 A–G, I)

The totals a reader should cite for the code that runs. `codestream_total` is
`decodeCodestream` and `decode_total` is `decode`, each with its diagnostics, on every input, for
the serial decoder and the parallel default. `default_total` and `strict_total` evaluate them at
`Limits.default` and `Limits.strict`; `default_stages` and `strict_stages` give each stage.

The totals of `PublicAPI` bound the reference meters. They stay valid and are the only ones that
also bound cumulative storage.
-/

namespace JPEG2000.Spec.Resources.Compiled.Public

open JPEG2000
open JPEG2000.Spec.ColorResources

/-! ## Totals -/

/-- Work of `decodeCodestream`: the stages of `Image.spend`, the text of the reached diagnostics
and the record of a returned error. -/
noncomputable def codestreamWork (L : Limits) (data : ByteArray) (red : Nat) : Nat :=
  Image.work L data red + (PublicAPI.nativeDiagnostics L data red).work +
    (PublicAPI.nativeDiagnostics L data red).record

/-- Bound of `codestreamWork` for `n` input bytes. -/
def codestreamBudget (L : Limits) (n : Nat) : Nat :=
  let cap := DiagnosticNative.scalarCap L n
  Image.budget L n + DiagnosticNative.eventBudget L n * DiagnosticCost.Text.workBound cap 128 24 +
    max 7 (6 + DiagnosticCost.Text.byteBound cap 128 24 + 2 * DiagnosticCost.bits cap)

/-- Work of `decode`: the native stages, the channel mapping, the display conversion, the text of
the reached diagnostics and the record of a returned error. Mapping, display and text carry the
prices of their reference meters. -/
noncomputable def decodeWork (L : Limits) (data : ByteArray) (opts : DecodeOptions) : Nat :=
  Image.work L data opts.reduce + (MappingPrefix.measuredPrefix L data opts).2 +
    (DisplayPrefix.measuredDisplay L data opts).2 + (PublicAPI.diagnostics L data opts).work +
    (PublicAPI.diagnostics L data opts).record

/-- Bound of `decodeWork` for `n` input bytes. -/
def decodeBudget (L : Limits) (n : Nat) : Nat :=
  Image.budget L n + MappingPrefix.metadataBudget L n + DisplayPrefix.displayBudget L n +
    PublicAPI.expressionBudget L n + PublicAPI.recordBudget L n

/-- **S3, compiled `decodeCodestream`.** -/
theorem codestream_total (L : Limits) (data : ByteArray) (red : Nat) :
    codestreamWork L data red ≤ codestreamBudget L data.size := by
  obtain ⟨w, _, r⟩ := PublicAPI.nativeDiagnostics_bound L data red
  exact Nat.add_le_add (Nat.add_le_add (Image.codestream_work L data red).1 w) r

/-- **S3, compiled `decode`.** -/
theorem decode_total (L : Limits) (data : ByteArray) (opts : DecodeOptions) :
    decodeWork L data opts ≤ decodeBudget L data.size := by
  obtain ⟨w, _, r⟩ := PublicAPI.diagnostics_bound L data opts
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Image.codestream_work L data opts.reduce).1 (MappingPrefix.image_mapping_work L data opts).2)
    (DisplayPrefix.display_work L data opts).2) w) r

/-! ## Larger inputs cost more -/

private theorem bits_mono {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  cases a with
  | zero => simp [Nat.log2_zero]
  | succ a =>
    exact (Nat.le_log2 (by omega)).2 (Nat.le_trans (Nat.log2_self_le (Nat.succ_ne_zero a)) h)

private theorem max_mono {a b c d : Nat} (x : a ≤ c) (y : b ≤ d) : max a b ≤ max c d := by omega

/-- Compares two copies of an expression that differ only in the number of input bytes. -/
local macro "grow" : tactic => `(tactic|
  repeat' with_reducible first
    | exact Nat.le_refl _
    | assumption
    | apply Nat.add_le_add
    | apply Nat.mul_le_mul
    | apply max_mono
    | apply bits_mono
    | apply Nat.div_le_div_right)

/-- The bound of each stage grows with the input. -/
theorem limit_mono (L : Limits) {n m : Nat} (h : n ≤ m) (s : Image.Stage) : Image.limit L n s ≤ Image.limit L m s := by
  cases s
  case component s =>
    cases s <;>
      · unfold Image.limit Image.tileShare Image.passShare Component.tileLimit
        grow
  case header =>
    unfold Image.limit HeaderPayload.headerBudget HeaderPayload.selectionBudget HeaderPayload.gatherBudget
      HeaderPayload.boxBudget HeaderPayload.mainBudget HeaderPayload.mainCodingBudget
      HeaderPayload.pointersBudget HeaderPayload.partsBudget HeaderPayload.resolutionBudget
      HeaderPayload.overrideBudget HeaderPayload.tileCodingBudget HeaderPayload.overrideBudget
      HeaderPayload.markerBudget HeaderPayload.tileBudget HeaderPayload.partBudget HeaderPayload.sortBudget
    grow
  case store => unfold Image.limit NativeCost.gatherLimit; grow
  case setup => unfold Image.limit; grow
  all_goals exact Nat.le_refl _

private theorem sum_le (xs : List Image.Stage) {f g : Image.Stage → Nat} (h : ∀ s, f s ≤ g s) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => simp only [List.map_cons, List.sum_cons]; have := h x; omega

private theorem cap_mono (L : Limits) {n m : Nat} (h : n ≤ m) :
    DiagnosticNative.scalarCap L n ≤ DiagnosticNative.scalarCap L m := by
  unfold DiagnosticNative.scalarCap DiagnosticHeader.scalarCap DiagnosticReconstruction.scalarCap
    DiagnosticBox.scalarCap DiagnosticMarker.scalarCap DiagnosticCoding.scalarCap
    DiagnosticPointers.scalarCap DiagnosticTilePart.scalarCap DiagnosticPacket.tileCap
    DiagnosticPacket.callbackCap
  grow
  exact Nat.le_refl _

private theorem event_mono (L : Limits) {n m : Nat} (h : n ≤ m) :
    DiagnosticNative.eventBudget L n ≤ DiagnosticNative.eventBudget L m := by
  unfold DiagnosticNative.eventBudget DiagnosticReconstruction.countBound DiagnosticHeader.eventBudget
    DiagnosticMarker.mainBudget DiagnosticPointers.eventBudget DiagnosticTilePart.eventBudget
    DiagnosticTilePart.readBudget DiagnosticTileMarkers.headerBudget
  grow
  all_goals exact Nat.le_refl _

private theorem text_mono {a b : Nat} (h : a ≤ b) :
    DiagnosticCost.Text.workBound a 128 24 ≤ DiagnosticCost.Text.workBound b 128 24 ∧
      max 7 (6 + DiagnosticCost.Text.byteBound a 128 24 + 2 * DiagnosticCost.bits a) ≤
        max 7 (6 + DiagnosticCost.Text.byteBound b 128 24 + 2 * DiagnosticCost.bits b) := by
  unfold DiagnosticCost.Text.workBound DiagnosticCost.Text.byteBound DiagnosticCost.bits
  constructor <;> grow

/-- Both totals grow with the input, so the figure at `maxInputBytes` covers every admitted
input. A longer input is refused before it is parsed (`PublicAPI.allocation_limits`). -/
theorem budget_mono (L : Limits) {n m : Nat} (h : n ≤ m) :
    codestreamBudget L n ≤ codestreamBudget L m ∧ decodeBudget L n ≤ decodeBudget L m ∧
      Image.compiledBudget L n ≤ Image.compiledBudget L m := by
  have native := sum_le Image.Stage.all (limit_mono L h)
  have cap := cap_mono L h
  have events := event_mono L h
  have wide : PublicAPI.scalarCap L n ≤ PublicAPI.scalarCap L m := by
    unfold PublicAPI.scalarCap DiagnosticImage.imageCap
    grow
  have mapping : MappingPrefix.metadataBudget L n ≤ MappingPrefix.metadataBudget L m := by
    have palette : min (n / 4) L.maxComponents ≤ min (m / 4) L.maxComponents := by omega
    unfold MappingPrefix.metadataBudget MappingPrefix.resolverBudget
    grow
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 5 palette) _
  have shown : DisplayPrefix.displayBudget L n ≤ DisplayPrefix.displayBudget L m := by
    unfold DisplayPrefix.displayBudget
    grow
    exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
      (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left h _) _) _) _) _) _) _
  refine ⟨?_, ?_, sum_le _ (limit_mono L h)⟩
  · exact Nat.add_le_add (Nat.add_le_add native (Nat.mul_le_mul events (text_mono cap).1)) (text_mono cap).2
  · refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add native mapping) shown) ?_) ?_
    · exact Nat.mul_le_mul (Nat.add_le_add_right events 1) (text_mono wide).1
    · exact (text_mono wide).2

/-! ## Numbers -/

/-- Bounds at the default limits, for the largest admitted input of `2 ^ 30` bytes. The stages
marked *reference* in `Image.Stage.reference` still carry the price of a reference meter. -/
theorem default_stages :
    let at' := Image.limit Limits.default Limits.default.maxInputBytes
    at' .setup ≤ 2 ^ 32 ∧ at' .header ≤ 2 ^ 162 ∧ at' .geometry ≤ 2 ^ 86 ∧
      at' .progression ≤ 2 ^ 47 ∧ at' .packets ≤ 2 ^ 111 ∧ at' .store ≤ 2 ^ 105 ∧
      at' (.component .walk) ≤ 2 ^ 42 ∧ at' (.component .gather) ≤ 2 ^ 67 ∧
      at' (.component .tier1) ≤ 2 ^ 57 ∧ at' (.component .dequant) ≤ 2 ^ 52 ∧
      at' (.component .wavelet) ≤ 2 ^ 57 ∧ at' (.component .wideDequant) ≤ 2 ^ 58 ∧
      at' (.component .wideWavelet) ≤ 2 ^ 67 ∧ at' .output ≤ 2 ^ 81 := by
  decide +kernel

/-- Bounds at `Limits.strict`, for the largest admitted input of `2 ^ 22` bytes. -/
theorem strict_stages :
    let at' := Image.limit Limits.strict Limits.strict.maxInputBytes
    at' .setup ≤ 2 ^ 26 ∧ at' .header ≤ 2 ^ 107 ∧ at' .geometry ≤ 2 ^ 48 ∧
      at' .progression ≤ 2 ^ 31 ∧ at' .packets ≤ 2 ^ 72 ∧ at' .store ≤ 2 ^ 68 ∧
      at' (.component .walk) ≤ 2 ^ 26 ∧ at' (.component .gather) ≤ 2 ^ 47 ∧
      at' (.component .tier1) ≤ 2 ^ 41 ∧ at' (.component .dequant) ≤ 2 ^ 36 ∧
      at' (.component .wavelet) ≤ 2 ^ 41 ∧ at' (.component .wideDequant) ≤ 2 ^ 42 ∧
      at' (.component .wideWavelet) ≤ 2 ^ 50 ∧ at' .output ≤ 2 ^ 61 := by
  decide +kernel

/-- **S3 at the default limits**, for every admitted input: `2 ^ 162` units for either API, of
which at most `2 ^ 67` belong to the stages metered as compiled. The packed-header price of the
reference meter makes up the difference. The reference total is above `2 ^ 252`. -/
theorem default_total (data : ByteArray) (admitted : data.size ≤ Limits.default.maxInputBytes) :
    (∀ red, codestreamWork Limits.default data red ≤ 2 ^ 162 ∧
      Image.compiledWork Limits.default data red ≤ 2 ^ 67) ∧
    (∀ opts, decodeWork Limits.default data opts ≤ 2 ^ 162) ∧
    2 ^ 252 ≤ PublicAPI.budget Limits.default Limits.default.maxInputBytes := by
  obtain ⟨a, b, c⟩ := budget_mono Limits.default admitted
  have x : codestreamBudget Limits.default Limits.default.maxInputBytes ≤ 2 ^ 162 := by decide +kernel
  have y : decodeBudget Limits.default Limits.default.maxInputBytes ≤ 2 ^ 162 := by decide +kernel
  have z : Image.compiledBudget Limits.default Limits.default.maxInputBytes ≤ 2 ^ 67 := by decide +kernel
  exact ⟨fun red => ⟨Nat.le_trans (codestream_total _ data red) (Nat.le_trans a x),
      Nat.le_trans (Image.codestream_work _ data red).2 (Nat.le_trans c z)⟩,
    fun opts => Nat.le_trans (decode_total _ data opts) (Nat.le_trans b y), by decide +kernel⟩

/-- **S3 at `Limits.strict`**, for every admitted input: `2 ^ 107` units, of which at most
`2 ^ 47` belong to the stages metered as compiled. The reference total is above `2 ^ 164`. -/
theorem strict_total (data : ByteArray) (admitted : data.size ≤ Limits.strict.maxInputBytes) :
    (∀ red, codestreamWork Limits.strict data red ≤ 2 ^ 107 ∧
      Image.compiledWork Limits.strict data red ≤ 2 ^ 47) ∧
    (∀ opts, decodeWork Limits.strict data opts ≤ 2 ^ 107) ∧
    2 ^ 164 ≤ PublicAPI.budget Limits.strict Limits.strict.maxInputBytes := by
  obtain ⟨a, b, c⟩ := budget_mono Limits.strict admitted
  have x : codestreamBudget Limits.strict Limits.strict.maxInputBytes ≤ 2 ^ 107 := by decide +kernel
  have y : decodeBudget Limits.strict Limits.strict.maxInputBytes ≤ 2 ^ 107 := by decide +kernel
  have z : Image.compiledBudget Limits.strict Limits.strict.maxInputBytes ≤ 2 ^ 47 := by decide +kernel
  exact ⟨fun red => ⟨Nat.le_trans (codestream_total _ data red) (Nat.le_trans a x),
      Nat.le_trans (Image.codestream_work _ data red).2 (Nat.le_trans c z)⟩,
    fun opts => Nat.le_trans (decode_total _ data opts) (Nat.le_trans b y), by decide +kernel⟩

end JPEG2000.Spec.Resources.Compiled.Public
