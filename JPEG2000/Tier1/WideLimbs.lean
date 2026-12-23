import JPEG2000.Tier1.WideModes

/-!
# Wide Tier-1 blocks on the compact pass kernels (Plan.md §§3, 5.1, 6; T.800 Annex D)

The coding decisions of Annex D do not depend on magnitudes, so a block with any number of
bit-planes can run the compact passes (`runPassM`). Magnitudes are kept in limbs of 31
planes: limb `c` holds planes `31c … 31c + 30`, and a new zeroed limb starts with the first
pass below a multiple of 31.
-/

namespace JPEG2000.Tier1.WideLimbs

open JPEG2000.Tier2.Geometry (Band)

/-- Compact pass state, D.5 error count, and the finished higher limbs, lowest first. -/
structure State where
  /-- Reader, flag words and the current limb. -/
  st : St
  /-- Bad segmentation symbols. -/
  bad : Nat
  /-- Finished limbs, the lowest one first. -/
  hi : List (Array UInt32)

/-- Pass `i` is the first one of a new limb. -/
@[inline] def startsLimb (K i : Nat) : Bool :=
  i != 0 && passKind i == 0 && passPlane K i % 31 == 30

/-- Keep the current limb and continue on a zeroed one. -/
def nextLimb (s : State) : State :=
  let ⟨⟨mq, fl, mags⟩, bad, hi⟩ := s
  let n := mags.size
  ⟨⟨mq, fl, Array.replicate n 0⟩, bad, mags :: hi⟩

/-- Pass `i` of a block with `K` planes, on the limb of its plane. -/
def runPass (m : Style) (g : Geo) (K : Nat) (s : State) (i : Nat) : State :=
  let ⟨st, bad, hi⟩ := if startsLimb K i then nextLimb s else s
  let (st, bad) := runPassM m g (K - 31 * (passPlane K i / 31)) st bad i
  ⟨st, bad, hi⟩

/-- `n` passes from pass `i`. -/
def runPasses (m : Style) (g : Geo) (K : Nat) : Nat → State → Nat → State
  | 0, s, _ => s
  | n + 1, s, i => runPasses m g K n (runPass m g K s i) (i + 1)

/-- The codeword segments from pass `i` (D.4). -/
def runSegments (m : Style) (data : ByteArray) (g : Geo) (K : Nat) : List Seg → Nat → State → State
  | [], _, s => s
  | sg :: rest, i, ⟨st, bad, hi⟩ =>
    runSegments m data g K rest (i + sg.passes)
      (runPasses m g K sg.passes ⟨startSegment m data st i sg, bad, hi⟩ i)

/-- Magnitude at bordered index `i`, in units of the lowest limb. -/
def limbsVal (i : Nat) : List (Array UInt32) → Nat
  | [] => 0
  | a :: rest => (fget a i).toNat + 2147483648 * limbsVal i rest

/-- The wide cell at bordered index `i`: `unit` is the weight of the lowest limb, `p` the
plane of the last pass and `sp` tells whether that was a significance propagation pass. -/
@[inline] def cellAt (fl : Array UInt32) (limbs : List (Array UInt32)) (unit p : Nat) (sp : Bool)
    (i : Nat) : WidePlain.Cell :=
  let f := fget fl i
  if f &&& (SIG ||| VIS ||| REF) == 0 then {}
  else if f &&& SIG == 0 then { visited := f &&& VIS != 0, refined := f &&& REF != 0 }
  else
    { mag := unit * limbsVal i limbs, sign := f &&& NEG != 0,
      lsbPlane := if sp && f &&& VIS == 0 then p + 1 else p,
      sig := true, visited := f &&& VIS != 0, refined := f &&& REF != 0 }

/-- Append `k` cells of a row from bordered index `i`. -/
@[specialize] def pushRow (cell : Nat → WidePlain.Cell) : Nat → Nat → Array WidePlain.Cell →
    Array WidePlain.Cell
  | 0, _, out => out
  | k + 1, i, out => pushRow cell k (i + 1) (out.push (cell i))

/-- Append `k` rows of `w` cells from bordered index `i`. -/
@[specialize] def pushRows (cell : Nat → WidePlain.Cell) (w : Nat) : Nat → Nat →
    Array WidePlain.Cell → Array WidePlain.Cell
  | 0, _, out => out
  | k + 1, i, out => pushRows cell w k (i + (w + 2)) (pushRow cell w i out)

/-- The raster after `n` passes. -/
def cells (w h K n : Nat) (s : State) : Array WidePlain.Cell :=
  let p := passPlane K (n - 1)
  let unit := 2 ^ (31 * (p / 31))
  let limbs := s.st.mags :: s.hi
  let fl := s.st.flags
  let sp := passKind (n - 1) == 0
  pushRows (fun i => cellAt fl limbs unit p sp i) w h (w + 3) (Array.mkEmpty (w * h))

/-- Decode a validated partition from the initial state. -/
def decode (m : Style) (data : ByteArray) (w h : Nat) (b : Band) (K : Nat) (segs : List Seg)
    (n : Nat) : Array WidePlain.Cell × Nat :=
  let g : Geo := { w, h, st := w + 2, zc := zcFor b, hzc := zcFor_size b }
  let size := (w + 2) * (h + 2)
  let s := runSegments m data g K segs 0
    ⟨⟨MQ.Dec.init data 0 0 MQ.tier1Contexts, Array.replicate size 0, Array.replicate size 0⟩, 0, []⟩
  (cells w h K n s, s.bad)

end JPEG2000.Tier1.WideLimbs
