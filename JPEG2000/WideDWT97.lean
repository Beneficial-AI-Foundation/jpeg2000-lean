import JPEG2000.WideQuant
import JPEG2000.WideReversible
import JPEG2000.WideLift

/-!
# Wide fixed-point inverse 9/7 (Plan.md §§4, 5.1, 5.4, 7; T.800 F.3, Table F.4)

Each multiplication uses a ratio of integers. Rounding after the product keeps the
binary scale of the Mallat samples. Each pass materialises one bounded array per line.

The definitions up to `synthesize` are the reference. The compiled decoder runs
`synthesizeFast` (task 9.17), which uses the 64-bit cells of `WideLift` when every coefficient
lies in `[-2^56, 2^56]` and the reference otherwise.
-/

namespace JPEG2000.WideDWT97

open Header (Rect)
open DWT53 (halfRect srcIdx lnb rnb)
open Tier2.Geometry (rectArea)
open WideQuant (Plane)

/-- Round a product by the exact coefficient `num / den` to the nearest fixed-point
unit, taking ties toward positive infinity. The filter uses positive denominators. -/
@[inline] def product (num den x : Int) : Int := (num * x + den / 2) / den

/-- Common denominator of the five Table F.4 decimals. -/
def unit : Int := 1000000000000000

/-- Numerator of the synthesis scaling coefficient K. -/
def kNum : Int := 1230174104914001

/-- F-7 combines its two parity scalings into one pass and has four lifting passes. -/
inductive Step where
  /-- Multiply even cells by K and odd cells by its reciprocal. -/
  | scale
  /-- Add the rounded neighbour sum times `num / unit` at the selected parity. -/
  | lift (even : Bool) (num : Int)

/-- The signed lifting numerators implement subtraction of δ, γ, β and α in order. -/
def steps : List Step :=
  [.scale, .lift true (-443506852043971), .lift false (-882911075530934),
    .lift true 52980118572961, .lift false 1586134342059924]

/-- One output cell. Read the two adjacent opposite-parity samples only for an
active lifting update. -/
@[inline] def Step.cell (s : Step) (even : Bool) (x : Int) (adjacent : Unit → Int) : Int :=
  match s with
  | .scale => if even then product kNum unit x else product unit kNum x
  | .lift p num => if even = p then x + product num unit (adjacent ()) else x

/-- Apply the remaining F-7 passes to one line using the F-4 reflected neighbours. -/
def passes (a n : Nat) : List Step → Array Int → Array Int
  | [], xs => xs
  | s :: ss, xs =>
    passes a n ss (Array.ofFn (n := n) fun i =>
      s.cell ((a + i.val) % 2 == 0) (xs.getD i.val 0)
        (fun _ => xs.getD (lnb i.val) 0 + xs.getD (rnb n i.val) 0))

/-- F.3.6 on one interleaved line. An odd-origin singleton undergoes floor
division by two, including for negative inputs. -/
def line (a n : Nat) (read : Nat → Int) : Array Int :=
  if n ≤ 1 then Array.ofFn (n := n) fun i => if a % 2 = 0 then read i else read i / 2
  else passes a n steps (Array.ofFn (n := n) fun i => read i)

/-- Synthesize parallel lines, indexed by line number then local position. An empty
axis requires no line headers, even if the other dimension is large. -/
def lines (a n count : Nat) (read : Nat → Nat → Int) : Array (Array Int) :=
  if n = 0 then #[] else Array.ofFn (n := count) fun i => line a n (read i)

/-- Read one cell from a family of rows or columns. -/
@[inline] def atLine (ls : Array (Array Int)) (i k : Nat) : Int := (ls.getD i #[]).getD k 0

/-- Reconstruct the coarser LL first. Detail reads preserve the original stride.
Horizontal synthesis precedes vertical synthesis at every requested resolution. -/
def synthesize (p : Array Int) (stride : Nat) (r : Rect) : Nat → Vector Int (rectArea r)
  | 0 => ⟨WideReversible.raster r.width r.height fun x y => p.getD (y * stride + x) 0,
      by simp [WideReversible.raster, rectArea]⟩
  | n + 1 =>
    let low := halfRect r
    let ll := synthesize p stride low n
    let read := fun y x =>
      let col := srcIdx r.x0 low.width x
      let row := srcIdx r.y0 low.height y
      if (r.x0 + x) % 2 = 0 ∧ (r.y0 + y) % 2 = 0 then
        ll.toArray.getD (row * low.width + col) 0
      else p.getD (row * stride + col) 0
    let rows := lines r.x0 r.width r.height read
    let cols := lines r.y0 r.height r.width fun x y => atLine rows y x
    ⟨WideReversible.raster r.width r.height (atLine cols),
      by simp [WideReversible.raster, rectArea]⟩

/-! ### Fixed-width synthesis (task 9.17)

`synthesize` allocates several GMP integers per lifting step. Coefficients of a stream without a
region of interest stay below `2^48`, and synthesis adds less than eight bits to them, so
`WideLift.synth` handles them in 64-bit cells. It returns `none` when a sample is outside its
checked range, and the reference then runs on the same input. -/

private theorem ofFn_getD {α : Type} {d : α} (n : Nat) (g : Fin n → α) (k : Nat) (hk : k < n) :
    (Array.ofFn g).getD k d = g ⟨k, hk⟩ := by
  rw [← Array.getElem_eq_getD (h := by simpa using hk), Array.getElem_ofFn]

/-- One step of `passes` on a line given as a function. -/
private def act (a n : Nat) (x : Nat → Int) (s : Step) (k : Nat) : Int :=
  s.cell ((a + k) % 2 == 0) (x k) (fun _ => x (lnb k) + x (rnb n k))

private theorem passes_getD (a n : Nat) (hn : 2 ≤ n) (ss : List Step) :
    ∀ (xs : Array Int) (x : Nat → Int), (∀ k, k < n → xs.getD k 0 = x k) →
      ∀ k, k < n → (passes a n ss xs).getD k 0 = ss.foldl (act a n) x k := by
  induction ss with
  | nil => intro xs x h; exact h
  | cons s ss ih =>
    intro xs x h k hk
    unfold passes
    refine ih _ (act a n x s) (fun j hj => ?_) k hk
    rw [ofFn_getD n _ j hj]
    have hl : lnb j < n := by unfold lnb; split <;> omega
    have hr : rnb n j < n := by unfold rnb; split <;> omega
    simp only [h j hj, h _ hl, h _ hr, act]

private theorem act_scale (a n : Nat) (x : Nat → Int) : act a n x .scale = fun k =>
    if k % 2 = a % 2 then (1230174104914001 * x k + 500000000000000) / 1000000000000000
    else (1000000000000000 * x k + 615087052457000) / 1230174104914001 := by
  funext k
  unfold act Step.cell
  by_cases h : k % 2 = a % 2
  · simp only [h, ↓reduceIte, show ((a + k) % 2 == 0) = true by rw [beq_iff_eq]; omega]; rfl
  · simp only [h, ↓reduceIte, show ((a + k) % 2 == 0) = false by rw [beq_eq_false_iff_ne]; omega]; rfl

private theorem act_lift (a n : Nat) (x : Nat → Int) (p : Bool) (num : Int) :
    act a n x (.lift p num) = fun k =>
      if k % 2 = (if p then a % 2 else 1 - a % 2) then
        x k + (num * (x (lnb k) + x (rnb n k)) + 500000000000000) / 1000000000000000
      else x k := by
  funext k
  unfold act Step.cell
  cases p <;> by_cases h : (a + k) % 2 = 0
  · simp only [h, Bool.false_eq_true, ↓reduceIte, show ¬ k % 2 = 1 - a % 2 by omega, BEq.rfl,
      Bool.true_eq_false]
  · simp only [Bool.false_eq_true, ↓reduceIte, show k % 2 = 1 - a % 2 by omega,
      show ((a + k) % 2 == 0) = false by rw [beq_eq_false_iff_ne]; exact h]; rfl
  · simp only [h, ↓reduceIte, show k % 2 = a % 2 by omega, BEq.rfl]; rfl
  · simp only [↓reduceIte, show ¬ k % 2 = a % 2 by omega, Bool.false_eq_true,
      show ((a + k) % 2 == 0) = false by rw [beq_eq_false_iff_ne]; exact h]

private theorem steps_synthLine (a n : Nat) (x : Nat → Int) :
    steps.foldl (act a n) x = WideLift.synthLine (a % 2) n x := by
  simp only [steps, List.foldl_cons, List.foldl_nil, act_scale, act_lift, ↓reduceIte,
    Bool.false_eq_true]
  rfl

private theorem line_getD (a n : Nat) (read : Nat → Int) (k : Nat) (hk : k < n) :
    (line a n read).getD k 0 = WideLift.lineVal a n read k := by
  unfold line WideLift.lineVal
  by_cases h : n ≤ 1
  · simp only [h, ↓reduceIte]
    rw [ofFn_getD n _ k hk]
  · simp only [h, ↓reduceIte]
    rw [passes_getD a n (by omega) steps _ read (fun j hj => ofFn_getD n _ j hj) k hk,
      steps_synthLine]

private theorem atLine_lines (a n count : Nat) (read : Nat → Nat → Int) (i k : Nat)
    (hi : i < count) (hk : k < n) :
    atLine (lines a n count read) i k = WideLift.lineVal a n (read i) k := by
  unfold atLine lines
  rw [ite_eq_right (by omega), ofFn_getD count _ i hi]
  exact line_getD a n _ k hk

private theorem raster_getD (w h : Nat) (f : Nat → Nat → Int) (y x : Nat) (hy : y < h) (hx : x < w) :
    (WideReversible.raster w h f).getD (y * w + x) 0 = f x y := by
  have m := Nat.mul_le_mul_right w (show y + 1 ≤ h by omega)
  rw [Nat.succ_mul] at m
  unfold WideReversible.raster
  rw [ofFn_getD _ _ _ (by rw [Nat.mul_comm w h]; omega)]
  dsimp only
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx,
    Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hx, Nat.zero_add]

private theorem lineVal_congr {a n : Nat} {f g : Nat → Int} (h : ∀ k, k < n → f k = g k) (k : Nat)
    (hk : k < n) : WideLift.lineVal a n f k = WideLift.lineVal a n g k := by
  rw [← line_getD a n f k hk, ← line_getD a n g k hk]
  have e : (fun i : Fin n => f i.val) = fun i => g i.val := funext fun i => h i.val i.isLt
  unfold line
  simp only [h _ (Fin.isLt _)]

/-- `WideLift.synthVal` is the reference synthesis, cell by cell. -/
private theorem synthesize_val (p : Array Int) (stride : Nat) (n : Nat) :
    ∀ (r : Rect) (y x : Nat), y < r.height → x < r.width →
      (synthesize p stride r n).toArray.getD (y * r.width + x) 0 =
        WideLift.synthVal (fun i => p.getD i 0) stride r n y x := by
  induction n with
  | zero => intro r y x hy hx; exact raster_getD _ _ _ y x hy hx
  | succ n ih =>
    intro r y x hy hx
    unfold synthesize WideLift.synthVal WideLift.synthValWith
    dsimp only
    rw [raster_getD _ _ _ y x hy hx, atLine_lines _ _ _ _ _ _ hx hy]
    refine lineVal_congr (fun k hk => ?_) y hy
    rw [atLine_lines _ _ _ _ _ _ hk hx]
    refine lineVal_congr (fun j hj => ?_) x hx
    by_cases c : (r.x0 + j) % 2 = 0 ∧ (r.y0 + k) % 2 = 0
    · rw [ite_eq_left c, ite_eq_left c]
      exact ih _ _ _ (WideLift.low_lt rfl hk c.2) (WideLift.low_lt rfl hj c.1)
    · rw [ite_eq_right c, ite_eq_right c]

/-- `synthesize` in 64-bit cells when they suffice (equal by `synthesize_eq_fast`). -/
def synthesizeFast (p : Array Int) (stride : Nat) (r : Rect) (n : Nat) : Vector Int (rectArea r) :=
  if n = 0 then synthesize p stride r n
  else
    match WideLift.pack (-72057594037927936) 72057594037927936 p with
    | none => synthesize p stride r n
    | some q =>
      match WideLift.synth q stride r n with
      | none => synthesize p stride r n
      | some a =>
        if h : a.size = rectArea r then ⟨a.map WideLift.decode, by simpa using h⟩
        else synthesize p stride r n

/-- The compiled decoder runs `synthesizeFast`; it equals the reference on every input. -/
@[csimp] theorem synthesize_eq_fast : @synthesize = @synthesizeFast := by
  funext p stride r n
  unfold synthesizeFast
  split
  · rfl
  split
  · rfl
  rename_i q hq
  split
  · rfl
  rename_i a ha
  split
  · rename_i hs
    have R := WideLift.synth_spec q (fun i => p.getD i 0) stride
      (WideLift.pack_spec (by decide) (by decide) hq) n r a ha
    apply Vector.toArray_inj.mp
    apply Array.ext
    · simp [hs]
    intro i h1 h2
    have hi : i < r.width * r.height := by simpa [rectArea] using h1
    have hw : 0 < r.width := by
      rcases Nat.eq_zero_or_pos r.width with e | e
      · rw [e, Nat.zero_mul] at hi; omega
      · exact e
    have hy : i / r.width < r.height := Nat.div_lt_of_lt_mul hi
    have hx := Nat.mod_lt i hw
    have e : i / r.width * r.width + i % r.width = i := Nat.div_add_mod' i r.width
    have c := R.cell _ _ hy hx
    rw [← synthesize_val p stride n r _ _ hy hx, e] at c
    have ia : i < a.size := by simpa using h2
    rw [← Array.getElem_eq_getD (h := ia), ← Array.getElem_eq_getD (h := h1)] at c
    simp only [Array.getElem_map]
    exact (WideLift.decode_eq c.1 c.2).symm
  · rfl

/-- Checked Annex F inverse on the wide dequantiser's actual packed plane. The
type carries the raster length. Validate both endpoints and the resource ceilings
before allocating any intermediate line or raster. -/
def idwt97 (L : Limits) (p : Plane) (nl : Nat) : Except Error Plane := do
  L.check (.at .dwt) .decompLevels nl
  L.check (.at .dwt) .workSamples (rectArea p.rect)
  if p.rect.x1 < p.rect.x0 ∨ p.rect.y1 < p.rect.y0 then
    throw (.malformed (.at .dwt) "inverted wide Mallat rectangle")
  if nl = 0 ∨ rectArea p.rect = 0 then return p
  return ⟨p.rect, synthesize p.samples.toArray p.rect.width p.rect nl⟩

end JPEG2000.WideDWT97
