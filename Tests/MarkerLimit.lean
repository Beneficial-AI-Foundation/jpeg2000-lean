import JPEG2000.Lenient
import Tests.Adversarial

/-!
# The limit on marker segments (task 9.23; Plan.md §3 rule 3, §4 S3 and S5)

T.800 A.2–A.4, A.7. `Limits.maxMarkerSegments` counts every marker of the main header and of all
tile-part headers. For each stream the suite knows that number: with a limit of exactly that many
the stream is read, and with one less it is refused with `LimitKind.markerSegments`, by the strict
and by the lenient parser.

* markers in the main header, in tile-part headers, and in both; with and without a body;
* damaged streams, which only the lenient parser reads: a skipped tile-part, a truncated one, and a
  tile that is left out all count;
* streams of a few megabytes that the decoder accepted before the limit existed.
-/

namespace JPEG2000.Tests.MarkerLimit

open JPEG2000 JPEG2000.Marker JPEG2000.Header
open JPEG2000.Tests.Adversarial

/-- Report a failed check. -/
def expect (name : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.println s!"  FAIL {name}"
  return 1

/-- The lenient header and the number of damaged regions. -/
def lenient (L : Limits) (d : ByteArray) : Except Error (Header × Nat) :=
  (JPEG2000.Lenient.parseHeader L d {}).map fun (h, r) => (h, r.total)

/-- Markers that a parsed header keeps. -/
def kept (h : Header) : Nat :=
  h.tiles.foldl (fun a t => t.tile.parts.foldl (fun a p => a + p.markers.size) a) h.main.markers.size

/-- Whether the parser refused the marker segments, with this bound. -/
def refused {α : Type} (bound : Nat) : Except Error α → Bool
  | .error (.limitExceeded l .markerSegments v b) => l.stage == .marker && b == bound && b < v
  | _ => false

/-- Whether the refused marker is the first one over the bound. -/
def next {α : Type} (bound : Nat) : Except Error α → Bool
  | .error (.limitExceeded _ .markerSegments v _) => v == bound + 1
  | _ => false

/-- An intact stream with `n` markers. -/
def intact (name : String) (n : Nat) (d : ByteArray) : IO Nat := do
  let at_ : Limits := { maxMarkerSegments := n }
  let under : Limits := { maxMarkerSegments := n - 1 }
  let mut f := 0
  f := f + (← expect s!"{name}: {n} markers, strict"
    (match parse at_ d with | .ok h => kept h == n | .error _ => false))
  f := f + (← expect s!"{name}: {n} markers, lenient"
    (match lenient at_ d with | .ok (h, bad) => kept h == n && bad == 0 | .error _ => false))
  f := f + (← expect s!"{name}: one over, strict"
    (refused (n - 1) (parse under d) && next (n - 1) (parse under d)))
  f := f + (← expect s!"{name}: one over, lenient"
    (refused (n - 1) (lenient under d) && next (n - 1) (lenient under d)))
  return f

/-- A damaged stream with `n` markers, of which the lenient parser keeps `left`. The strict parser
refuses it for another reason. -/
def damaged (name : String) (n left : Nat) (d : ByteArray) : IO Nat := do
  let at_ : Limits := { maxMarkerSegments := n }
  let under : Limits := { maxMarkerSegments := n - 1 }
  let mut f := 0
  f := f + (← expect s!"{name}: strict"
    (match parse at_ d with | .ok _ => false | .error e => !e.isLimit))
  f := f + (← expect s!"{name}: {n} markers"
    (match lenient at_ d with | .ok (h, bad) => kept h == left && bad == 1 | .error _ => false))
  f := f + (← expect s!"{name}: one over" (refused (n - 1) (lenient under d)))
  return f

/-- A comment without text. -/
def com : Seg := (Code.COM, ba [0, 1])

/-- An unknown segment with an empty body. -/
def unknown : Seg := (0xFF70, .empty)

/-- `d` with `n` markers `0xFF30`, which have no body, in front of its first tile-part. -/
def bare (n : Nat) (d : ByteArray) : ByteArray :=
  match parse {} d with
  | .ok h => d.extract 0 h.main.endPos ++ times n (marker 0xFF30) ++ d.extract h.main.endPos d.size
  | .error _ => .empty

/-- Three tiles in a row. Tile `t` has `segs t` in its header. -/
def three (segs : Nat → List Seg) (extra : List Seg := []) : Stream :=
  { (plain 48 16 1 0 .empty).tiles 16 16 with
    extra, parts := (List.range 3).map fun t => { isot := t, segs := segs t, data := zeros 1 } }

/-- Runs the suite. -/
def run : IO Nat := do
  let mut f := 0
  -- `SOC`, `SIZ`, `COD`, `QCD`, and `SOT`, `SOD` of each tile-part.
  let one := plain 16 16 1 0 (zeros 1)
  f := f + (← intact "smallest stream" 6 (build one))
  f := f + (← intact "main header" 26 (build { one with extra := List.replicate 20 com }))
  f := f + (← intact "main header, unknown" 26 (build { one with extra := List.replicate 20 unknown }))
  f := f + (← intact "main header, no body" 26 (bare 20 (build one)))
  f := f + (← intact "one tile-part" 26 (build (one.part ({ · with segs := List.replicate 20 com }))))
  f := f + (← intact "three tiles" 16 (build (three fun t => List.replicate (2 * t) com)))
  f := f + (← intact "main header and tiles" 23
    (build (three (fun t => List.replicate (2 * t) unknown) (List.replicate 7 com))))
  f := f + (← intact "tile-parts of one tile" 14 (build { one with
    parts := (List.range 4).map fun i =>
      { tpsot := i, tnsot := 4, segs := if i = 3 then [com, com] else [],
        data := if i = 0 then zeros 1 else .empty } }))
  -- Tile 1 has `COM`, an empty `PPT`, which is an error, and two more `COM`: 6 markers.
  let bad : List Seg := [com, (Code.PPT, .empty), com, com]
  f := f + (← damaged "skipped tile-part" 14 8 (build (three fun t => if t = 1 then bad else [])))
  -- The last tile-part claims more data than there is.
  let short := three fun t => if t = 2 then [com, com, com] else []
  f := f + (← damaged "truncated tile-part" 13 13 (build { short with
    parts := short.parts.map fun p => if p.isot = 2 then { p with psot := some 1000 } else p }))
  -- Tile 1 has two `PPT` with one index, and is left out.
  let ppt : Seg := (Code.PPT, ba [0, 0])
  f := f + (← damaged "tile left out" 12 8 (build (three fun t => if t = 1 then [ppt, ppt] else [])))
  -- The limits themselves: the first two were accepted before task 9.23.
  let d := Limits.default
  let s := Limits.strict
  let room := d.maxMarkerSegments - 6
  let small := bare room (build one)
  f := f + (← expect "default: 2^20 markers" ((parse d small).toOption.map kept == some (1 <<< 20)))
  let large := bare (room + 1) (build one)
  f := f + (← expect "default: 2^20 + 1 markers"
    (refused (1 <<< 20) (parse d large) && refused (1 <<< 20) (lenient d large)))
  let tile := build (one.part ({ · with segs := List.replicate 2000000 unknown }))
  f := f + (← expect "default: 2 million unknown segments in a tile-part"
    (refused (1 <<< 20) (parse d tile) && refused (1 <<< 20) (lenient d tile)))
  f := f + (← expect "strict limits: 4096 and 4097 markers"
    ((parse s (bare 4090 (build one))).isOk && refused 4096 (parse s (bare 4091 (build one)))))
  return f

end JPEG2000.Tests.MarkerLimit
