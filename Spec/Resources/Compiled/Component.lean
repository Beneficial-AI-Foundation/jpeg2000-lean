import Spec.Resources.Compiled.Block
import Spec.Resources.Compiled.Census
import Spec.Resources.Compiled.Quant
import Spec.Resources.Compiled.Wavelet
import Spec.Resources.NativeCost

/-!
# Work of the tile-components in the compiled decoder (Plan.md §3 rule 3, §4 S3, §6; T.800 B–F)

`Stage` lists the steps between the packet store and the component samples. `spend` is what one
component of one tile spends in each of them, on its real packet store, and `tile_work` bounds
the sum over all components of a tile by `tileLimit`, one line per stage.

**Reservation.** Every attempt that the dispatcher makes is charged for *all* records of the
component. The serial loop decodes a prefix of them, up to the first error. The block window
(`Parallel.foldSlide`) decodes a longer prefix and none twice (`ParallelWork.tier1_work`), and
the component window starts more components than the serial loop, never one twice
(`ParallelWork.tile_work`). So one figure covers the serial and the parallel decoder.

**Exchanging a price.** A stage appears in `spend`, in `tileLimit` and in one lemma of its own.
Metering a loop that still has a reference price changes these three places.
-/

namespace JPEG2000.Spec.Resources.Compiled.Component

open JPEG2000 JPEG2000.Header JPEG2000.Bytes JPEG2000.Tier2.Packet
open JPEG2000.Tier2.Geometry (Band TileCompGeom rectArea)
open AssemblyCost (Store topology selectedSum planeArea rangeCount)
open Census

/-- The steps of one tile-component. -/
inductive Stage where
  /-- Visits of the four loops over resolutions, precincts, bands and code-blocks. -/
  | walk
  /-- Range checks and gathering of split codewords (`Block.gatherWork`). -/
  | gather
  /-- Tier-1 calls, compact and wide (`Block.compactMeter`, `Block.wideMeter`). -/
  | tier1
  /-- Zero fill of the packed plane and the packed dequantiser (`dequant_work`). -/
  | dequant
  /-- Packed 5/3 and 9/7 transforms (`Wavelet.wordMeter`). -/
  | wavelet
  /-- Zero fill and dequantiser of the exact plane. **Reference price.** -/
  | wideDequant
  /-- Exact 5/3 and 9/7 transforms. **Reference price.** -/
  | wideWavelet
  deriving DecidableEq, Repr

/-- All stages. -/
def Stage.all : List Stage := [.walk, .gather, .tier1, .dequant, .wavelet, .wideDequant, .wideWavelet]

/-- Which attempts the dispatcher makes: packed, exact. -/
def attempts (L : Limits) (data : ByteArray) (tc : TileCompGeom) (d F red : Nat) (ps : Store) :
    Bool × Bool :=
  match tc.params.transform with
  | .reversible53 =>
    let a := WaveletCost.dispatch53 L data tc d F red ps
    (a.compact, a.wide)
  | .irreversible97 =>
    let a := WaveletCost.dispatch97 L data tc d F red ps true
    (a.compact, a.wide)

/-- The Mallat plane that the packed transform receives, if the packed attempt reaches it. -/
def packedPlane (L : Limits) (data : ByteArray) (tc : TileCompGeom) (d F red : Nat) (ps : Store) :
    Option Plane :=
  match tc.params.transform with
  | .reversible53 => ReconstructionCost.input53 L data tc d F red ps
  | .irreversible97 => (JPEG2000.IrreversibleDispatch.compactBands L data tc d F red ps).toOption

/-- Whether the irreversible path is taken. -/
def irrev (tc : TileCompGeom) : Bool := tc.params.transform == .irreversible97

/-- Charge if the call succeeds. -/
def onOk {α : Type} (x : Except Error α) (n : Nat) : Nat := match x with | .ok _ => n | .error _ => 0

/-- What a tile-component spends in one stage, over both precision attempts. -/
def spendOn (L : Limits) (data : ByteArray) (tc : TileCompGeom) (d F red : Nat) (ps : Store) :
    Stage → Nat :=
  let nl := tc.params.levels - red
  let p := tc.params
  let rc := Assemble.reduceRect tc.rect red
  let a := attempts L data tc d F red ps
  let packed := fun n => if a.1 then n else 0
  let wide := fun n => if a.2 then n else 0
  fun
  | .walk => (a.1.toNat + a.2.toNat) * topology nl ps fun _ _ _ => 0
  | .gather => (a.1.toNat + a.2.toNat) * selectedSum nl ps fun _ _ cb => Block.gatherWork data cb
  | .tier1 =>
    packed (selectedSum nl ps fun r b cb => (Block.compactMeter data p r b cb).2) +
      wide (selectedSum nl ps fun r b cb => (Block.wideMeter data p r b cb).2)
  | .dequant =>
    packed (4 * planeArea tc red + selectedSum nl ps fun r b cb => (nl + 1) +
      onOk (Block.compactMeter data p r b cb).1 (cb.geom.rect.height * (cb.geom.rect.width + 1)))
  | .wavelet =>
    packed (match packedPlane L data tc d F red ps with
      | none => 0
      | some z => (Wavelet.wordMeter (irrev tc) z rc nl).2.visits)
  | .wideDequant =>
    wide (ReconstructionCost.assemblyRate NativeCost.prices * (planeArea tc red +
      selectedSum nl ps fun r b cb => (nl + 1) +
        onOk (Block.wideMeter data p r b cb).1 (2 * rectArea cb.geom.rect)))
  | .wideWavelet =>
    wide (ReconstructionCost.wideDue NativeCost.prices L (irrev tc) nl
      (JPEG2000.WideAssembly.tileComp L data tc d F red ps))

/-- `spendOn` at the arguments of the tile dispatcher. -/
def spend (L : Limits) (h : Header) (data : ByteArray) (g : Progression.Layout) (c : Coding)
    (a : Option TileCodeBlocks) (red : Nat) (i : Fin g.numComps) : Stage → Nat :=
  spendOn L data (g.comp i) (h.siz.components.getD i default).depth.toNat
    (Assemble.fracBitsOf h.siz (c.mctApplies h.siz) i) red (AssemblyCost.selected a i)

/-! ## Sums over the store -/

private theorem range_le {α : Type} (xs : Array α) (d : α) (F : α → Nat) (z : F d = 0) (n : Nat) :
    ((List.range n).map fun j => F (xs.getD j d)).sum ≤ total xs F := by
  have aux (ys : List α) (n : Nat) : ((List.range n).map fun j => F (ys.getD j d)).sum ≤ (ys.map F).sum := by
    induction ys generalizing n with
    | nil => simp [z, List.map_const', List.sum_replicate_nat]
    | cons y ys ih =>
      cases n with
      | zero => simp
      | succ n =>
        rw [List.range_succ_eq_map]
        simp only [List.map_cons, List.map_map, List.sum_cons, Function.comp_def, List.getD_cons_zero,
          List.getD_cons_succ]
        exact Nat.add_le_add_left (ih n) _
  have := aux xs.toList n
  simpa [total, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD] using this

/-- Price of one precinct when a visit costs one unit and a record costs `W` more. -/
private def visit (W : CodeBlock → Nat) (p : PrecinctOut) : Nat :=
  1 + total p.bands fun b => 1 + total b.blocks fun cb => 1 + W cb

private theorem walk_le (nl : Nat) (ps : Store) (w : Nat → Band → CodeBlock → Nat) (W : CodeBlock → Nat)
    (h : ∀ r b cb, w r b cb ≤ W cb) :
    topology nl ps w ≤ (nl + 1) + total ps fun row => total row (visit W) := by
  have split {α : Type} (xs : List α) (f F : α → Nat) (le : ∀ x, f x ≤ F x) :
      (xs.map fun x => 1 + f x).sum ≤ (xs.map fun x => 1 + F x).sum := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x xs ih => simp only [List.map_cons, List.sum_cons]; have := le x; omega
  have ones (xs : List Nat) (f : Nat → Nat) : (xs.map fun x => 1 + f x).sum = xs.length + (xs.map f).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  have rows := range_le ps #[] (fun row => total row (visit W)) rfl (min (nl + 1) ps.size)
  change ((List.range' 0 (min (nl + 1) ps.size)).map fun r => 1 + _).sum ≤ _
  rw [ones, List.length_range', ← List.range_eq_range']
  refine Nat.add_le_add (Nat.min_le_left ..) (Nat.le_trans ?_ rows)
  have each (r : Nat) (xs : List Nat) (f F : Nat → Nat) (le : ∀ x, f x ≤ F x) : (xs.map f).sum ≤ (xs.map F).sum := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x xs ih => simp only [List.map_cons, List.sum_cons]; have := le x; omega
  refine each 0 _ _ _ fun r => ?_
  refine split _ _ _ fun p => ?_
  refine split _ _ _ fun b => ?_
  refine split _ _ _ fun cb => ?_
  split
  · exact h ..
  · exact Nat.zero_le _

private theorem selected_le (nl : Nat) (ps : Store) (w : Nat → Band → CodeBlock → Nat) (W : CodeBlock → Nat)
    (h : ∀ r b cb, w r b cb ≤ W cb) :
    selectedSum nl ps w ≤ total ps fun row => total row fun p => total p.bands fun b => total b.blocks W := by
  have each {α : Type} (xs : List α) (f F : α → Nat) (le : ∀ x, f x ≤ F x) : (xs.map f).sum ≤ (xs.map F).sum := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x xs ih => simp only [List.map_cons, List.sum_cons]; have := le x; omega
  have rows := range_le ps #[] (fun row => total row fun p => total p.bands fun b => total b.blocks W) rfl
    (min (nl + 1) ps.size)
  refine Nat.le_trans ?_ rows
  rw [List.range_eq_range']
  refine each _ _ _ fun r => ?_
  refine each _ _ _ fun p => ?_
  refine each _ _ _ fun b => ?_
  refine each _ _ _ fun cb => ?_
  split
  · exact h ..
  · exact Nat.zero_le _

/-! ## One component -/

private theorem loop_pres {α β : Type} (P : β → Prop) (f : α → β → Except Error β)
    (keep : ∀ a b z, P b → f a b = .ok z → P z) (xs : List α) (b z : β) (hb : P b)
    (ok : forIn xs b (fun a b => do let z ← f a b; pure (ForInStep.yield z)) = .ok z) : P z := by
  refine Tier2Equiv.forIn_inv P _ ?_ _ _ _ hb ok
  intro a b r hb h
  obtain ⟨y, h', e⟩ := Tier2Equiv.bind_ok h
  cases e
  exact keep _ _ _ hb h'

private theorem blocks_pres {α : Type} (P : α → Prop) (nl : Nat) (ps : Store) (init out : α)
    (step : α → Nat → Band → CodeBlock → Except Error α)
    (keep : ∀ a r b cb z, P a → step a r b cb = .ok z → P z) (start : P init)
    (ok : JPEG2000.WideAssembly.visitBlocks nl ps init step = .ok out) : P out := by
  unfold JPEG2000.WideAssembly.visitBlocks at ok
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', ← Array.forIn_toList, bind_pure] at ok
  refine loop_pres P _ (fun r a z ha h => ?_) _ _ _ start ok
  refine loop_pres P _ (fun p a z ha h => ?_) _ _ _ ha h
  refine loop_pres P _ (fun bo a z ha h => ?_) _ _ _ ha h
  refine Tier2Equiv.forIn_inv P _ ?_ _ _ _ ha h
  intro cb a z ha h
  split at h
  · obtain ⟨y, h', e⟩ := Tier2Equiv.bind_ok h
    cases e
    exact keep _ _ _ _ _ ha h'
  · cases h; exact ha

/-- The exact Mallat plane covers the reduced rectangle of its component. -/
private theorem exact_rect {L : Limits} {data : ByteArray} {tc : TileCompGeom} {d F red : Nat} {ps : Store}
    {q : JPEG2000.WideQuant.Plane} (ok : JPEG2000.WideAssembly.tileComp L data tc d F red ps = .ok q) :
    q.rect = Assemble.reduceRect tc.rect red := by
  unfold JPEG2000.WideAssembly.tileComp at ok
  dsimp only at ok
  split at ok
  · cases ok
  obtain ⟨_, _, ok⟩ := Tier2Equiv.bind_ok ok
  obtain ⟨_, _, ok⟩ := Tier2Equiv.bind_ok ok
  obtain ⟨z, zero, ok⟩ := Tier2Equiv.bind_ok ok
  rw [JPEG2000.WideAssembly.visitDecoded_eq] at ok
  refine blocks_pres (fun p : JPEG2000.WideQuant.Plane => p.rect = _) _ _ _ _ _ ?_ ?_ ok
  · intro a r b cb z ha h
    obtain ⟨cs, _, h⟩ := Tier2Equiv.bind_ok h
    exact (AssemblyCost.wide_storage h).1.trans ha
  · unfold JPEG2000.WideQuant.zeroChecked at zero
    obtain ⟨_, _, zero⟩ := Tier2Equiv.bind_ok zero
    dsimp only at zero
    split at zero <;> cases zero
    rfl

/-- Visits of one packed wavelet level per cell. Planes with fewer than `2 ^ 30` cells and line
entries take the word loops (176 for the 9/7, which covers the 5/3); limits that admit larger
planes fall back to the reference ceiling. -/
def waveRate (L : Limits) : Nat :=
  if L.maxWorkSamples < 1073741824 ∧ L.maxImageSide * 8 < 1073741824 then 176 else 4500

private theorem wave_le {L : Limits} (irrev : Bool) (z : Plane) (r : Rect) {nl D : Nat} (hd : nl ≤ D)
    (area : r.width * r.height ≤ L.maxWorkSamples) (hw : r.width ≤ L.maxImageSide)
    (hh : r.height ≤ L.maxImageSide) :
    (Wavelet.wordMeter irrev z r nl).2.visits ≤
      (7 + D * (5 * D + 13)) + (32 + D * waveRate L) * (r.width * r.height) := by
  have shape : (7 + D * (5 * D + 13)) + (32 + D * waveRate L) * (r.width * r.height) =
      7 + 32 * (r.width * r.height) + D * (5 * D + waveRate L * (r.width * r.height) + 13) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]; omega
  rw [shape]
  by_cases same : z.width = r.width ∧ z.height = r.height
  · obtain ⟨_, _, small, large, _⟩ := Wavelet.word_work irrev z r nl _ D (Nat.le_refl _) hd
    by_cases cap : L.maxWorkSamples < 1073741824 ∧ L.maxImageSide * 8 < 1073741824
    · have sm : Wavelet.Small z := by
        unfold Wavelet.Small DWT53.batch
        rw [same.1, same.2]
        omega
      refine Nat.le_trans (small sm) ?_
      rw [show waveRate L = 176 from ite_eq_left cap]
      have := Nat.mul_le_mul_left D (show 5 * D + 48 * (r.width * r.height) + 13 ≤
        5 * D + 176 * (r.width * r.height) + 13 by omega)
      unfold Wavelet.wordBudget Wavelet.lineBudget
      cases irrev <;> simp <;> omega
    · rw [show waveRate L = 4500 from ite_eq_right cap]
      by_cases sm : Wavelet.Small z
      · refine Nat.le_trans (small sm) ?_
        have := Nat.mul_le_mul_left D (show 5 * D + 48 * (r.width * r.height) + 13 ≤
          5 * D + 4500 * (r.width * r.height) + 13 by omega)
        have := Nat.mul_le_mul_left D (show 5 * D + 176 * (r.width * r.height) + 13 ≤
          5 * D + 4500 * (r.width * r.height) + 13 by omega)
        unfold Wavelet.wordBudget Wavelet.lineBudget
        cases irrev <;> simp <;> omega
      · have big := large sm
        have ref := (WaveletCost.compact_work irrev z r nl _ D (Nat.le_refl _) hd).2.1
        have := Nat.mul_le_mul_left D (show 5 * D + 4500 * (r.width * r.height) + 5 ≤
          5 * D + 4500 * (r.width * r.height) + 13 by omega)
        unfold WaveletCost.compactBudget at ref
        omega
  · have one : (Wavelet.wordMeter irrev z r nl).2.visits = 1 := by
      have same' : ¬ (z.width = r.x1 - r.x0 ∧ z.height = r.y1 - r.y0) := same
      unfold Wavelet.wordMeter Wavelet.transformMeter
      cases irrev <;> simp only [Bool.false_eq_true, ↓reduceIte, dite_eq_right same']
    omega

/-- Prices of the exact transforms, at the wider of the two sample widths. -/
def widePrices (L : Limits) : WaveletCost.Prices := ReconstructionCost.widePrices NativeCost.prices L true

/-- Part of `WaveletCost.wideBudget` that does not depend on the area. -/
def wideBase (L : Limits) : Nat :=
  let p := widePrices L
  5 * p.visit + p.header + L.maxDecompLevels * (10 * p.visit + 3 * p.header)

/-- Exact wavelet price of one cell. -/
def wideRate (L : Limits) : Nat :=
  let p := widePrices L
  (p.integer + 2 * p.visit) +
    L.maxDecompLevels * (100 * p.visit + 12 * p.header + 2 * p.reference + 13 * p.integer)

private theorem wide_linear (p : WaveletCost.Prices) (A D : Nat) :
    WaveletCost.wideBudget p A D =
      (5 * p.visit + p.header + D * (10 * p.visit + 3 * p.header)) +
        ((p.integer + 2 * p.visit) + D * (100 * p.visit + 12 * p.header + 2 * p.reference +
          13 * p.integer)) * A := by
  unfold WaveletCost.wideBudget WaveletCost.levelBudget
  have e : (10 + 100 * A) * p.visit + (3 + 12 * A) * p.header + 2 * A * p.reference + 13 * A * p.integer =
      (10 * p.visit + 3 * p.header) + (100 * p.visit + 12 * p.header + 2 * p.reference + 13 * p.integer) * A := by
    simp only [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm A]; omega
  rw [e, Nat.mul_add D, Nat.add_mul (p.integer + 2 * p.visit), Nat.mul_comm A (p.integer + 2 * p.visit),
    Nat.mul_assoc D]
  omega

private theorem wide_le {L : Limits} (irrev : Bool) (nl : Nat) (r : Rect)
    (z : Except Error JPEG2000.WideQuant.Plane) (shape : ∀ q, z = .ok q → q.rect = r) :
    ReconstructionCost.wideDue NativeCost.prices L irrev nl z ≤ wideBase L + wideRate L * rectArea r := by
  cases z with
  | error => exact Nat.zero_le _
  | ok q =>
    have rect := shape q rfl
    have grow (p : WaveletCost.Prices) {a A d D : Nat} (ha : a ≤ A) (hd : d ≤ D) :
        WaveletCost.wideBudget p a d ≤ WaveletCost.wideBudget p A D := by
      unfold WaveletCost.wideBudget WaveletCost.levelBudget
      repeat' first | apply Nat.add_le_add | apply Nat.mul_le_mul
      all_goals omega
    have line := wide_linear (widePrices L) (rectArea r) L.maxDecompLevels
    refine Nat.le_trans ?_ (Nat.le_of_eq line)
    cases irrev
    · refine Nat.le_trans ((WaveletCost.wide53_work L q.rect nl q.samples.toArray).1.weighted
        (ReconstructionCost.widePrices NativeCost.prices L false)) ?_
      rw [rect]
      refine Nat.le_trans (grow _ (Nat.min_le_left ..) (Nat.min_le_right ..)) ?_
      unfold WaveletCost.wideBudget WaveletCost.levelBudget widePrices ReconstructionCost.widePrices
        ReconstructionCost.waveBits WaveletCost.signedBits
      simp only [Bool.false_eq_true, ↓reduceIte]
      repeat' first | apply Nat.add_le_add | apply Nat.mul_le_mul
      all_goals omega
    · refine Nat.le_trans ((WaveletCost.wide97_work L q nl).1.weighted _) ?_
      rw [rect]
      exact grow _ (Nat.min_le_left ..) (Nat.min_le_right ..)

/-! ## One tile -/

/-- Counts of a tile's packet store: precincts, code-blocks, passes, ranges. -/
structure Counts where
  /-- Precincts. -/
  precincts : Nat
  /-- Code-block records. -/
  blocks : Nat
  /-- Coding passes, which also bound the segments. -/
  passes : Nat
  /-- Byte ranges. -/
  ranges : Nat

/-- The store of one tile keeps within the counts. -/
structure Counts.Holds (n : Counts) (a : Option TileCodeBlocks) : Prop where
  /-- Precincts. -/
  precincts : ∀ out, a = some out → precinctSum (fun _ => 1) out.comps ≤ n.precincts
  /-- At most three bands belong to a precinct. -/
  bands : ∀ out, a = some out → ∀ ps ∈ out.comps, ∀ row ∈ ps, ∀ p ∈ row, p.bands.size ≤ 3
  /-- Records. -/
  blocks : tileSum (fun _ => 1) a ≤ n.blocks
  /-- Passes. -/
  passes : tileSum passCount a ≤ n.passes
  /-- Segments. -/
  segments : tileSum (·.segments.size) a ≤ n.passes
  /-- Ranges. -/
  ranges : tileSum rangeCount a ≤ n.ranges

/-- Bound of each stage over the components of one tile: `n` input bytes, `nc` components, `A`
sample cells and the counts of its packet store. -/
def tileLimit (L : Limits) (n nc A : Nat) (c : Counts) : Stage → Nat
  | .walk => 2 * ((L.maxDecompLevels + 1) * nc + 4 * c.precincts + c.blocks)
  | .gather => 2 * (2 * c.passes + (2 + 3 * n) * c.ranges)
  | .tier1 => 2 * (145000 * c.blocks + 132014 * c.passes)
  | .dequant => 4 * A + (L.maxDecompLevels + 8193) * c.blocks
  | .wavelet => (7 + L.maxDecompLevels * (5 * L.maxDecompLevels + 13)) * nc +
      (32 + L.maxDecompLevels * waveRate L) * A
  | .wideDequant => ReconstructionCost.assemblyRate NativeCost.prices *
      (A + (L.maxDecompLevels + 8193) * c.blocks)
  | .wideWavelet => wideBase L * nc + wideRate L * A

/-- Sum over the components of a tile. -/
def tileSpend (L : Limits) (h : Header) (data : ByteArray) (g : Progression.Layout) (c : Coding)
    (a : Option TileCodeBlocks) (red : Nat) (s : Stage) : Nat :=
  ((List.finRange g.numComps).map fun i => spend L h data g c a red i s).sum

private theorem sum_mono {α : Type} (xs : List α) (f g : α → Nat) (h : ∀ x, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => simp only [List.map_cons, List.sum_cons]; have := h x; omega

private theorem sum_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_const {α : Type} (xs : List α) (k : Nat) : (xs.map fun _ => k).sum = k * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.mul_succ]; omega

private theorem fin_range (n : Nat) (f : Nat → Nat) :
    ((List.finRange n).map fun i => f i.val).sum = ((List.range n).map f).sum := by
  congr 1
  apply List.ext_getElem <;> simp

private theorem areas (g : Progression.Layout) (red u v : Nat) :
    ((List.finRange g.numComps).map fun (i : Fin g.numComps) => u + v * planeArea (g.comp i) red).sum =
      u * g.numComps + v * Resources.tileCells g red := by
  rw [fin_range g.numComps fun j => u + v * planeArea (g.comp j) red, List.range_eq_range']
  exact ReconstructionCost.gridTotal g red u v

/-- A price of records summed over the components of a tile. -/
private theorem records (a : Option TileCodeBlocks) (n : Nat) (F : Store → Nat) (z : F #[] = 0) :
    ((List.finRange n).map fun (i : Fin n) => F (AssemblyCost.selected a i)).sum ≤
      match a with | none => 0 | some out => total out.comps F := by
  rw [fin_range n fun j => F (AssemblyCost.selected a j)]
  cases a with
  | none =>
    have : ∀ j, F (AssemblyCost.selected none j) = 0 := fun _ => z
    simp only [this, sum_const, Nat.zero_mul, Nat.le_refl]
  | some out => exact range_le out.comps #[] F z n

/-- A price of records, summed over the store of a tile. -/
private theorem priced (a : Option TileCodeBlocks) (n : Nat) (W : CodeBlock → Nat)
    (nl : Fin n → Nat) (w : Fin n → Nat → Band → CodeBlock → Nat) (h : ∀ i r b cb, w i r b cb ≤ W cb) :
    ((List.finRange n).map fun (i : Fin n) => selectedSum (nl i) (AssemblyCost.selected a i) (w i)).sum ≤
      tileSum W a := by
  refine Nat.le_trans (sum_mono _ _ _ fun i => selected_le (nl i) _ (w i) W (h i)) ?_
  have := records a n (fun ps => total ps fun row => total row fun p => total p.bands fun b =>
    total b.blocks W) rfl
  cases a <;> exact this

private theorem once {a : Bool} {x y : Nat} (h : x ≤ y) : (if a then x else 0) ≤ y := by
  cases a <;> simp [h]

private theorem twice (a b : Bool) (x : Nat) : (a.toNat + b.toNat) * x ≤ 2 * x :=
  Nat.mul_le_mul_right x (by cases a <;> cases b <;> decide)

private theorem sum_mul {α : Type} (xs : List α) (k : Nat) (f : α → Nat) :
    (xs.map fun x => k * f x).sum = k * (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem tile_add (V W : CodeBlock → Nat) (a : Option TileCodeBlocks) :
    tileSum (fun cb => V cb + W cb) a = tileSum V a + tileSum W a := by
  cases a with
  | none => rfl
  | some out => exact storeSum_add ..

private theorem tile_mul (W : CodeBlock → Nat) (k : Nat) (a : Option TileCodeBlocks) :
    tileSum (fun cb => k * W cb) a = k * tileSum W a := by
  cases a with
  | none => rfl
  | some out => exact storeSum_mul ..

private theorem tile_const (k : Nat) (a : Option TileCodeBlocks) :
    tileSum (fun _ => k) a = k * tileSum (fun _ => 1) a := by
  rw [← tile_mul]; simp only [Nat.mul_one]

private theorem span (a b d : Nat) : cdiv b d - cdiv a d ≤ b - a := by
  cases d with
  | zero => simp [cdiv]
  | succ d =>
    have mult : b - a ≤ (b - a) * (d + 1) := by rw [Nat.mul_succ]; omega
    have bound := Nat.div_le_div_right (c := d + 1)
      (show b + (d + 1) - 1 ≤ (a + (d + 1) - 1) + (b - a) * (d + 1) by omega)
    rw [Nat.add_mul_div_right _ _ (Nat.succ_pos d)] at bound
    exact Nat.sub_le_of_le_add (by simpa [cdiv, Nat.add_comm] using bound)

/-- The sides of a reduced tile-component are within the image side limit, for any
header with `HeaderFacts`. -/
theorem sides_of {L : Limits} {data : ByteArray} {h : Header} {t : Nat} {g : Progression.Layout} {c : Coding}
    (facts : HeaderFacts L data h) (layout : Progression.Layout.ofHeader h t = .ok (g, c))
    (red i : Nat) (hi : i < g.numComps) :
    (Assemble.reduceRect (g.comp i).rect red).width ≤ L.maxImageSide ∧
      (Assemble.reduceRect (g.comp i).rect red).height ≤ L.maxImageSide := by
  obtain ⟨count, all⟩ := facts.tile_grid (red := red) layout
  obtain ⟨left, _, right, lower, _, upper⟩ := all i hi
  have caps := facts.within.2.2.1
  refine ⟨?_, ?_⟩
  · refine Nat.le_trans (Nat.le_trans (Nat.sub_le_sub_right right _) (Nat.sub_le_sub_left left _)) ?_
    exact Nat.le_trans (span ..) (Nat.le_trans (span ..) caps.1)
  · refine Nat.le_trans (Nat.le_trans (Nat.sub_le_sub_right upper _) (Nat.sub_le_sub_left lower _)) ?_
    exact Nat.le_trans (span ..) (Nat.le_trans (span ..) caps.2.1)

/-- The sides of a reduced tile-component are within the image side limit. -/
theorem sides {L : Limits} {data : ByteArray} {h : Header} {t : Nat} {g : Progression.Layout} {c : Coding}
    (parsed : Header.parse L data = .ok h) (layout : Progression.Layout.ofHeader h t = .ok (g, c))
    (red i : Nat) (hi : i < g.numComps) :
    (Assemble.reduceRect (g.comp i).rect red).width ≤ L.maxImageSide ∧
      (Assemble.reduceRect (g.comp i).rect red).height ≤ L.maxImageSide :=
  sides_of (.of_parse parsed) layout red i hi

/-- **One tile, stage by stage.** For every stage, the sum over all components of an admitted tile
of a header with `HeaderFacts` is within `tileLimit`. -/
theorem tile_work_of {L : Limits} {data : ByteArray} {h : Header} {t red : Nat} {g : Progression.Layout}
    {c : Coding} {a : Option TileCodeBlocks} {n : Counts} (facts : HeaderFacts L data h)
    (layout : Progression.Layout.ofHeader h t = .ok (g, c)) (holds : n.Holds a)
    (admitted : Resources.tileCells g red ≤ L.maxWorkSamples) (s : Stage) :
    tileSpend L h data g c a red s ≤ tileLimit L data.size g.numComps (Resources.tileCells g red) n s := by
  have levels (i : Fin g.numComps) : (g.comp i).params.levels - red ≤ L.maxDecompLevels :=
    Nat.le_trans (Nat.sub_le ..) (facts.params layout i red).1.levels
  have cells : ((List.finRange g.numComps).map fun (i : Fin g.numComps) => planeArea (g.comp i) red).sum =
      Resources.tileCells g red := by simpa using areas g red 0 1
  have area (i : Fin g.numComps) : planeArea (g.comp i) red ≤ Resources.tileCells g red := by
    have one := ReconstructionCost.areas_le g red (xs := [i.val])
      (List.singleton_sublist.mpr (List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩))
    simpa using one
  have blocks := holds.blocks
  have calls : tileSum (fun cb => Block.callPrice cb.segments.size (cb.segments.toList.map (·.passes)).sum) a ≤
      145000 * n.blocks + 132014 * n.passes := by
    have := holds.passes; have := holds.segments
    unfold Block.callPrice
    rw [tile_add, tile_add, tile_const, tile_mul, tile_mul]
    change 145000 * _ + 12 * _ + 132002 * tileSum passCount a ≤ _
    omega
  have decoded : tileSum (fun _ => L.maxDecompLevels + 8193) a ≤ (L.maxDecompLevels + 8193) * n.blocks := by
    rw [tile_const]; exact Nat.mul_le_mul_left _ blocks
  unfold tileSpend spend
  cases s
  case walk =>
    refine Nat.le_trans (sum_mono _ _ _ fun i => twice ..) ?_
    rw [sum_mul]
    refine Nat.mul_le_mul_left 2 ?_
    refine Nat.le_trans (sum_mono _ _ _ fun (i : Fin g.numComps) => Nat.le_trans
      (walk_le _ _ _ (fun _ => 0) fun _ _ _ => Nat.le_refl _)
      (Nat.add_le_add_right (Nat.succ_le_succ (levels i)) _)) ?_
    rw [sum_add, sum_const, List.length_finRange, Nat.add_assoc]
    refine Nat.add_le_add_left (Nat.le_trans (records a g.numComps (fun ps => total ps fun row => total row (visit fun _ => 0)) rfl) ?_) _
    cases a with
    | none => exact Nat.zero_le _
    | some out =>
      have per : total out.comps (fun ps => total ps fun row => total row (visit fun _ => 0)) ≤
          total out.comps fun ps => total ps fun row => total row fun p =>
            4 * 1 + total p.bands fun b => total b.blocks fun _ => 1 := by
        refine total_le _ _ _ fun ps hps => total_le _ _ _ fun row hrow => total_le _ _ _ fun p hp => ?_
        have few := holds.bands out rfl ps hps row hrow p hp
        have one : total p.bands (fun _ => 1) = p.bands.size := by simp [total, sum_const]
        unfold visit
        rw [total_add, one]
        simp only [Nat.add_zero]
        omega
      refine Nat.le_trans per ?_
      simp only [total_add, total_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left 4 (holds.precincts out rfl)) blocks
  case gather =>
    refine Nat.le_trans (sum_mono _ _ _ fun i => twice ..) ?_
    rw [sum_mul]
    refine Nat.mul_le_mul_left 2 (Nat.le_trans (priced a _ _ _ _ fun _ _ _ cb => Block.gather_le data cb) ?_)
    rw [tile_add, tile_mul, tile_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ holds.segments) (Nat.mul_le_mul_left _ holds.ranges)
  case tier1 =>
    refine Nat.le_trans (sum_mono _ _ _ fun i => Nat.add_le_add (once (Nat.le_refl _)) (once (Nat.le_refl _))) ?_
    rw [sum_add, tileLimit, Nat.two_mul]
    exact Nat.add_le_add
      (Nat.le_trans (priced a _ _ _ _ fun _ _ _ _ => (Block.compact_work ..).2) calls)
      (Nat.le_trans (priced a _ _ _ _ fun _ _ _ _ => (Block.wide_work ..).2) calls)
  case dequant =>
    refine Nat.le_trans (sum_mono _ _ _ fun i => once (Nat.le_refl _)) ?_
    rw [sum_add, sum_mul, cells]
    refine Nat.add_le_add_left (Nat.le_trans (priced a _ (fun _ => L.maxDecompLevels + 8193) _ _ ?_) decoded) _
    intro i r b cb
    have := levels i
    unfold onOk
    split
    · rename_i ok; have := (Block.compact_area ok).2; omega
    · omega
  case wavelet =>
    rw [tileLimit, ← areas]
    refine sum_mono _ _ _ fun i => once ?_
    split
    · exact Nat.zero_le _
    · exact wave_le _ _ _ (levels i) (Nat.le_trans (area i) admitted)
        (sides_of facts layout red i i.isLt).1 (sides_of facts layout red i i.isLt).2
  case wideDequant =>
    refine Nat.le_trans (sum_mono _ _ _ fun i => once (Nat.le_refl _)) ?_
    rw [sum_mul, sum_add, cells]
    refine Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.le_trans (priced a _ (fun _ => L.maxDecompLevels + 8193) _ _ ?_) decoded) _)
    intro i r b cb
    have := levels i
    unfold onOk
    split
    · rename_i ok; have := Block.exact_area ok; omega
    · omega
  case wideWavelet =>
    rw [tileLimit, ← areas]
    exact sum_mono _ _ _ fun i => once (wide_le _ _ _ _ fun q ok => exact_rect ok)

/-- **One tile, stage by stage.** For every stage, the sum over all components of an admitted tile
of a parsed codestream is within `tileLimit`. -/
theorem tile_work {L : Limits} {data : ByteArray} {h : Header} {t red : Nat} {g : Progression.Layout}
    {c : Coding} {a : Option TileCodeBlocks} {n : Counts} (parsed : Header.parse L data = .ok h)
    (layout : Progression.Layout.ofHeader h t = .ok (g, c)) (holds : n.Holds a)
    (admitted : Resources.tileCells g red ≤ L.maxWorkSamples) (s : Stage) :
    tileSpend L h data g c a red s ≤ tileLimit L data.size g.numComps (Resources.tileCells g red) n s :=
  tile_work_of (.of_parse parsed) layout holds admitted s

end JPEG2000.Spec.Resources.Compiled.Component
