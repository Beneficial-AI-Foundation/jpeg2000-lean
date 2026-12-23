import JPEG2000.ByteKeySort
import JPEG2000.TilePart

/-!
# Repeated pointer-segment indices in linear time
(Plan.md §3 rule 3, §8.7; T.800 A.7.1, A.7.3–A.7.5)

Task 9.3d. `TilePart.sortUnique` sorts pointer segments (`PPT`, `PLT`, `TLM`, `PPM`) by a one-byte
index and then looks for a repeated index. It uses insertion sort, which is quadratic. A valid input has at
most 256 segments. A damaged one may have any number, because the repetition is only found after
sorting: 40000 segments (240 KB) took 1.8 s, and ten times as many take a hundred times as long.

`sortUniqueFast` counts the indices when there are more than 256 segments. Some index is then
repeated, and the error names the smallest one, as the reference does. `sortUnique_eq_fast` proves the
two equal for every input.

`@[csimp]` replaces only code compiled after it, so `assembleTile` and `parsePointers`
are restated here. Lenient decoding
(`JPEG2000/Lenient.lean`) runs the fast version. The strict header parser is compiled earlier and still
runs the reference.
-/

namespace JPEG2000.TilePart

open JPEG2000.Marker JPEG2000.ByteKeySort

/-! ## The compiled versions -/

/-- `sortUnique`, finding a repeated key by counting when there are more elements than keys. -/
def sortUniqueFast {α : Type} (key : α → UInt8) (loc : Location) (what : String) (xs : Array α) :
    Except Error (Array α) :=
  match if xs.size ≤ 256 then none else firstDup (countedKeys key xs) with
  | some z => throw (.malformed loc s!"duplicate {what} = {z}")
  | none => do
    let s := xs.insertionSort (fun a b => key a < key b)
    match firstDup (s.toList.map key) with
    | some z => throw (.malformed loc s!"duplicate {what} = {z}")
    | none => return s

/-- Counting the keys changes no result and no error. -/
@[csimp] theorem sortUnique_eq_fast : @sortUnique = @sortUniqueFast := by
  funext α key loc what xs
  unfold sortUnique sortUniqueFast
  dsimp only
  by_cases h : xs.size ≤ 256
  · simp only [h, ↓reduceIte]; rfl
  · simp only [h, ↓reduceIte, sorted_keys]
    cases firstDup (countedKeys key xs) <;> rfl

/-- `partPlt`, compiled with `sortUniqueFast`. -/
def partPltFast (p : TilePartHeader) : Except Error (Array Nat) := do
  let plts := p.segments.filterMap fun | .plt x => some x | _ => none
  let plts ← sortUnique PLT.zplt (.atOffset .marker p.pos) "Zplt" plts
  return plts.foldl (fun acc x => acc ++ x.lengths) #[]

/-- The definition is the same. Only the compiled code differs. -/
@[csimp] theorem partPlt_eq_fast : @partPlt = @partPltFast := rfl

/-- `assembleTile`, compiled with `sortUniqueFast`. -/
def assembleTileFast (corr : Bool) (i : Nat) (parts : Array TilePartHeader) :
    Except Error Tile := do
  let loc : Location := .atOffset .marker ((parts[0]?.map (·.pos)).getD 0)
  let declared := parts.foldl (fun a p => if p.sot.tnsot ≠ 0 then p.sot.tnsot.toNat else a) 0
  let tn := if declared ≠ 0 ∧ corr then declared + 1 else declared
  if tn ≠ 0 ∧ tn ≠ parts.size then
    let note := if corr then s!" (corrected to {tn})"
      else if parts.size = tn + 1 then " (TPsot = TNsot without the TNsot correction)"
      else ""
    throw (.malformed loc s!"tile {i}: {parts.size} tile-parts, TNsot = {declared}{note}")
  let ppts := parts.foldl (fun acc p =>
    acc ++ p.segments.filterMap fun | .ppt x => some x | _ => none) #[]
  let ppts ← sortUnique PPT.zppt loc "Zppt" ppts
  let plt ← parts.foldlM (fun acc p => do return acc ++ (← partPlt p)) #[]
  return { index := i, parts, tnsot := tn, ppt := ppts.map PPT.body, plt }

/-- The definition is the same. Only the compiled code differs. -/
@[csimp] theorem assembleTile_eq_fast : @assembleTile = @assembleTileFast := rfl

/-- `parsePointers`, compiled with `sortUniqueFast`. -/
def parsePointersFast (L : Limits) (mh : MainHeader) (data : ByteArray) :
    Except Error (Array TLM × PPMData) := do
  let mut tlms : Array TLM := #[]
  let mut ppms : Array PPM := #[]
  let mut tlmEntries := 0
  for s in mh.pointers do
    let body ← rangeReader data { offset := s.offset, length := s.length }
    if s.code == Code.TLM then
      let t ← parseTLM L body
      tlmEntries := tlmEntries + t.entries.size
      L.check (.atOffset .marker s.offset) .tileParts tlmEntries
      tlms := tlms.push t
    else if s.code == Code.PPM then
      ppms := ppms.push (← parsePPM body)
  let loc : Location := .atOffset .marker mh.endPos
  let tlmSorted ← sortUnique TLM.ztlm loc "Ztlm" tlms
  let ppmSorted ← sortUnique PPM.zppm loc "Zppm" ppms
  let ranges := ppmSorted.toList.map PPM.body
  let total := ranges.foldl (fun a rg => a + rg.length) 0
  let chunks ← ppmChunks L data loc total ranges #[]
  return (tlmSorted, { segments := ppmSorted, chunks })

/-- The definition is the same. Only the compiled code differs. -/
@[csimp] theorem parsePointers_eq_fast : @parsePointers = @parsePointersFast := rfl

end JPEG2000.TilePart
