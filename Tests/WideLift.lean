import JPEG2000.WideDWT97
import JPEG2000.WideICT
import JPEG2000.WideOutput
import JPEG2000.ReversibleDispatch

/-!
# Fixed-width kernels of the wide path (tasks 9.17 and 9.19)

Plan.md §8; T.800 F.3, G.1, G.3. `synthesize_eq_fast`, `colour_eq_fast` and `prepare_eq_fast`
prove the compiled kernels equal to their references. This suite runs the compiled code against
references that are not replaced: `WideDWT97.lines`, the ICT rows, and the G.1 formula. The
magnitudes straddle the limits of the fixed-width code. It also checks that ordinary wide
inputs do take the fast path, which the equalities do not say.

For the reversible path (T.800 F.3, G.2), `wideSource_eq_fast` and `views_eq_fast` are the equalities;
the references are `WideReversible.idwt53` and `Spec.MCT.rctInv`, which are not replaced.
-/

namespace JPEG2000.Tests.WideLift

open JPEG2000.Tier2.Geometry (rectArea)
open JPEG2000.DWT53 (halfRect srcIdx)

/-- A linear congruential generator step. -/
def next (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

/-- `n` samples of magnitude up to `m`; about one in `sparse` is large, the others are bytes. -/
def samples (seed : UInt64) (n : Nat) (m : Nat) (sparse : Nat) : Array Int := Id.run do
  let mut s := next seed
  let mut a := Array.mkEmpty n
  for _ in [0:n] do
    s := next s
    let r := (s >>> 20).toNat
    let v : Int := if r % sparse = 0 then
        (if (r / sparse) % 5 = 0 then (m : Int) else ((r * (m / 1048576 + 1)) % (m + 1) : Nat))
      else (r / 7 % 256 : Nat)
    a := a.push (if (s >>> 13) % 2 = 0 then v else -v)
  return a

/-- The reference synthesis, written with `WideDWT97.lines`. -/
def reference (p : Array Int) (stride : Nat) (r : Header.Rect) : Nat → Array Int
  | 0 => WideReversible.raster r.width r.height fun x y => p.getD (y * stride + x) 0
  | n + 1 =>
    let low := halfRect r
    let ll := reference p stride low n
    let read := fun y x =>
      let col := srcIdx r.x0 low.width x
      let row := srcIdx r.y0 low.height y
      if (r.x0 + x) % 2 = 0 ∧ (r.y0 + y) % 2 = 0 then ll.getD (row * low.width + col) 0
      else p.getD (row * stride + col) 0
    let rows := WideDWT97.lines r.x0 r.width r.height read
    let cols := WideDWT97.lines r.y0 r.height r.width fun x y => WideDWT97.atLine rows y x
    WideReversible.raster r.width r.height (WideDWT97.atLine cols)

/-- Prints a failure line and returns 1 when `ok` is false. -/
def expect (name : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.eprintln s!"  FAIL wide lifting: {name}"
  return 1

/-- A plane from an array of the right size. -/
def plane (r : Header.Rect) (a : Array Int) : WideQuant.Plane :=
  ⟨r, Vector.ofFn fun i => a.getD i.val 0⟩

/-- Largest coefficient magnitudes, and whether the 64-bit cells must accept (`some true`) or
refuse (`some false`) them. -/
def magnitudes : List (Nat × Option Bool) :=
  [(200, some true), (2 ^ 31, some true), (2 ^ 48, some true), (2 ^ 56, none),
   (2 ^ 56 + 1, some false), (2 ^ 63, some false), (2 ^ 64 + 3, some false), (2 ^ 300, some false)]

/-- Inverse 9/7 on rectangles of every parity, including empty and one-sample axes. -/
def dwt : IO Nat := do
  let mut f := 0
  let mut seed : UInt64 := 917
  for (w, h) in [(1, 1), (1, 7), (6, 1), (2, 2), (3, 2), (2, 5), (9, 8), (16, 13), (0, 4), (5, 0)] do
    for (x0, y0) in [(0, 0), (1, 0), (0, 1), (3, 5)] do
      let r : Header.Rect := { x0, y0, x1 := x0 + w, y1 := y0 + h }
      for nl in [1, 2, 5] do
        for (m, fast) in magnitudes do
          seed := next seed
          let a := (samples seed (w * h) m 3).mapIdx fun i v => if i = 0 then (m : Int) else v
          let name := s!"{w}x{h} at ({x0},{y0}), {nl} levels, magnitude {m}"
          match WideDWT97.idwt97 {} (plane r a) nl with
          | .error e => f := f + (← expect s!"{name}: {e}" false)
          | .ok q => f := f + (← expect name (q.samples.toArray == reference a w r nl))
          if w * h > 0 then
            let taken := (JPEG2000.WideLift.pack (-72057594037927936) 72057594037927936 a).bind
              fun q => JPEG2000.WideLift.synth q w r nl
            f := f + (← expect s!"{name}: fast path {taken.isSome}"
              (fast.all fun b => b == taken.isSome))
  return f

/-- Inverse ICT with samples on both sides of the 64-bit limit in one plane. -/
def ict : IO Nat := do
  let mut f := 0
  let r : Header.Rect := { x0 := 0, y0 := 0, x1 := 37, y1 := 11 }
  for m in [200, 2 ^ 31, 2 ^ 45, 2 ^ 59, 2 ^ 59 + 1, 2 ^ 63, 2 ^ 64, 2 ^ 300] do
    let c (seed : UInt64) : WideICT.Component := ⟨plane r (samples seed (rectArea r) m 2), 18⟩
    let (y, cb, cr) := (c 1, c 2, c 3)
    match WideICT.ictInverse {} y cb cr with
    | .error e => f := f + (← expect s!"ICT: {e}" false)
    | .ok (red, green, blue) =>
      let at' (p : WideICT.Component) (i : Nat) := p.samples.toArray.getD i 0
      let ok := (List.range (rectArea r)).all fun i =>
        at' red i == WideICT.red (at' y i) (at' cr i) &&
        at' green i == WideICT.green (at' y i) (at' cb i) (at' cr i) &&
        at' blue i == WideICT.blue (at' y i) (at' cb i)
      f := f + (← expect s!"ICT at magnitude {m}" ok)
  return f

/-- G.1 rounding, shift and clamp for every precision and scale in use. -/
def output : IO Nat := do
  let mut f := 0
  for d in [1, 2, 8, 12, 26, 31, 33, 38] do
    for signed in [false, true] do
      if hd : 1 ≤ d ∧ d ≤ 38 then
        let r : Bytes.NativeSampleRange := ⟨d, signed, hd, _, _, rfl, rfl⟩
        for F in [0, 1, 26 - d, 25, 40] do
          let kernel := WideOutput.prepare r F
          let half : Int := 2 ^ F / 2
          let near := (2 : Int) ^ (d + F)
          let zs := (samples (d * 64 + F).toUInt64 60 (2 ^ (d + F)) 2).toList ++
            [near, -near, near / 2, -near / 2, near / 2 - half, near / 2 - half - 1, -near / 2 - half,
             -near / 2 - half - 1, near - half, near - half - 1, -half, -half - 1,
             2 ^ 60, 2 ^ 60 + 1, -2 ^ 60, -2 ^ 60 - 1, 2 ^ 63, 2 ^ 64, -2 ^ 64, 2 ^ 300, -2 ^ 300]
          let ok := zs.all fun z => (kernel.sample z).val ==
            Spec.MCT.clamp r.lo r.hi ((z + half) / 2 ^ F + Spec.MCT.dcOffset signed d)
          f := f + (← expect s!"G.1, depth {d}, signed {signed}, {F} fractional bits" ok)
  return f

/-- Largest samples for the 5/3 path: 31-bit to 38-bit coefficients, and both sides of the range of
the 64-bit cells. -/
def magnitudes53 : List (Nat × Option Bool) :=
  [(200, some true), (2 ^ 31, some true), (2 ^ 37, some true), (2 ^ 44, some true), (2 ^ 56, none),
   (2 ^ 56 + 1, some false), (2 ^ 64 + 3, some false), (2 ^ 300, some false)]

/-- Inverse 5/3 on rectangles of every parity, including empty and one-sample axes. -/
def dwt53 : IO Nat := do
  let mut f := 0
  let mut seed : UInt64 := 919
  for (w, h) in [(1, 1), (1, 7), (6, 1), (2, 2), (3, 2), (2, 5), (9, 8), (16, 13), (0, 4), (5, 0)] do
    for (x0, y0) in [(0, 0), (1, 0), (0, 1), (3, 5)] do
      let r : Header.Rect := { x0, y0, x1 := x0 + w, y1 := y0 + h }
      for nl in [0, 1, 2, 5] do
        for (m, fast) in magnitudes53 do
          seed := next seed
          let a := (samples seed (w * h) m 2).mapIdx fun i v => if i = 0 then -(m : Int) else v
          let name := s!"5/3, {w}x{h} at ({x0},{y0}), {nl} levels, magnitude {m}"
          match ReversibleDispatch.wideSource {} (plane r a) nl, WideReversible.idwt53 {} r nl a with
          | .ok s, .ok q =>
            f := f + (← expect name (s.width == w && s.height == h &&
              (List.range (w * h)).all fun i => s.get? i == q[i]?))
          | _, _ => f := f + (← expect s!"{name}: error" false)
          if w * h > 0 && nl > 0 then
            let taken := (JPEG2000.WideLift53.synth53 a w r nl).isSome
            f := f + (← expect s!"{name}: fast path {taken}" (fast.all fun b => b == taken))
  -- Errors come from the same checks in the same order.
  let r : Header.Rect := { x0 := 0, y0 := 0, x1 := 3, y1 := 2 }
  let same (L : Limits) (r : Header.Rect) (nl : Nat) : Bool :=
    let a := (plane r #[1, 2, 3, 4, 5, 6]).samples.toArray
    match ReversibleDispatch.wideSource L (plane r a) nl, WideReversible.idwt53 L r nl a with
    | .error d, .error e => toString d == toString e
    | _, _ => false
  f := f + (← expect "5/3: too many levels" (same { ({} : Limits) with maxDecompLevels := 1 } r 2))
  f := f + (← expect "5/3: too many samples" (same { ({} : Limits) with maxWorkSamples := 5 } r 1))
  f := f + (← expect "5/3: inverted rectangle" (same {} { x0 := 4, y0 := 0, x1 := 3, y1 := 2 } 1))
  return f

/-- Inverse RCT: exact and compact sources, on both sides of the 64-bit limit. -/
def rct : IO Nat := do
  let mut f := 0
  let n := 37 * 11
  let limit : Nat := 2 ^ 59
  for m in [200, 2 ^ 31, 2 ^ 38, limit, limit + 1, 2 ^ 64, 2 ^ 300] do
    let src (seed : UInt64) : Array Int := (samples seed n m 2).push m
    let (a, b, c) := (src 1, src 2, (src 3).map (- ·))
    let s (v : Array Int) : NativeOutput.Source := .exact (n + 1) 1 fun i => v.getD i.val 0
    let (red, green, blue) := ReversibleDispatch.views (s a) (s b) (s c)
    f := f + (← expect s!"RCT at magnitude {m}" ((List.range (n + 1)).all fun i =>
      (red.get? i, green.get? i, blue.get? i) ==
        let v := Spec.MCT.rctInv (a.getD i 0, b.getD i 0, c.getD i 0)
        (some v.1, some v.2.1, some v.2.2)))
    let taken := (ReversibleDispatch.colourCells (-(limit : Int)) limit (s a) (s b) (s c) (n + 1) 0
      #[] #[] #[]).isSome
    f := f + (← expect s!"RCT at magnitude {m}: fast path {taken}" (taken == decide (m ≤ limit)))
  -- Compact planes whose colours overflow 32 bits.
  let fill (v : Int32) : NativeOutput.Source :=
    .plane ((List.range 6).foldl (fun p i => if h : i < p.width * p.height then p.set i v h else p)
      (Bytes.Plane.zero 3 2))
  let (red, green, blue) := ReversibleDispatch.views (fill 2147483647) (fill (-2147483648)) (fill 2147483647)
  let v := Spec.MCT.rctInv (2147483647, -2147483648, 2147483647)
  f := f + (← expect "RCT on compact planes" ((List.range 7).all fun i =>
    let e (x : Int) := if i < 6 then some x else none
    red.get? i == e v.1 && green.get? i == e v.2.1 && blue.get? i == e v.2.2))
  return f

/-- Runs the suite; returns the number of failures. -/
def run : IO Nat := do
  let f := (← dwt) + (← ict) + (← output) + (← dwt53) + (← rct)
  IO.println "  wide lifting: 9/7, 5/3, ICT, RCT and G.1 kernels against their references"
  return f

end JPEG2000.Tests.WideLift
