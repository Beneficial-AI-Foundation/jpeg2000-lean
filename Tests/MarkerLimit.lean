import JPEG2000.Lenient
import Tests.Adversarial

/-!
# The limits on marker segments and packet lengths (tasks 9.23, 9.25; Plan.md §3 rule 3, §4 S3 and S5)

T.800 A.2–A.4, A.7. `Limits.maxMarkerSegments` counts every marker of the main header and of all
tile-part headers. For each stream the suite knows that number: with a limit of exactly that many
the stream is read, and with one less it is refused with `LimitKind.markerSegments`, by the strict
and by the lenient parser.

* markers in the main header, in tile-part headers, and in both; with and without a body;
* damaged streams, which only the lenient parser reads: a skipped tile-part, a truncated one, and a
  tile that is left out all count;
* streams of a few megabytes that the decoder accepted before the limit existed.

The lengths in `PLT` segments (A.7.3) count against `maxPackets`. The parsers stop storing them when the
count passes the limit, and refuse at the end. The suite compares both parsers with the ones that store
everything (`fullTileParts`, `fullLenient`), errors included, and looks at how much the state holds.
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

/-! ## Packet lengths -/

open JPEG2000.TilePart JPEG2000.Lenient in
/-- The strict parser of the tile-parts that stores all packet lengths. It repeats the body of
`parseTileParts`, whose compiled form is the bounded one. -/
def fullTileParts (L : Limits) (mh : MainHeader) (r : Bytes.Reader) : Except Error (Array Tile) := do
  let n := numTiles mh.siz
  L.check (.atOffset r.stage r.pos) .tiles n
  let c : Ctx := { limits := L, csiz := mh.siz.csiz, numTiles := n,
                   ppm := mh.pointers.any (·.code == Code.PPM) }
  let st ← tilePartLoop c r.remaining
    { parts := Array.replicate n #[], total := 0,
      pocEntries := mh.poc.foldl (fun a p => a + p.entries.size) 0, markers := mh.markers.size } r
  assembleTiles L (tnsotCorrection st.parts st.firstDone) st.parts n 0 0 #[]

open JPEG2000.TilePart JPEG2000.Lenient in
/-- The lenient parser of the tile-parts that stores all packet lengths, as it was before task 9.25. -/
def fullLenient (L : Limits) (mh : MainHeader) (r : Bytes.Reader) : LM (Array Tile) := do
  let n := numTiles mh.siz
  L.check (.atOffset r.stage r.pos) .tiles n
  let c : Ctx := { limits := L, csiz := mh.siz.csiz, numTiles := n,
                   ppm := mh.pointers.any (·.code == Code.PPM) }
  let st ← partLoop c r.remaining
    { parts := Array.replicate n #[], total := 0,
      pocEntries := mh.poc.foldl (fun a p => a + p.entries.size) 0, markers := mh.markers.size } r
  tileLoop L (tnsotCorrection st.parts st.firstDone) st.parts n 0 0 #[]

/-- The main header of `d` and the reader after it. -/
def front (L : Limits) (d : ByteArray) : Except Error (MainHeader × Bytes.Reader) :=
  parseMainHeader L (Bytes.Reader.ofByteArray d)

/-- Both parsers of the tile-parts of `d` return what the ones without the bound return. A lenient
result without `PLT` lengths is compared with the full one after dropping them there. -/
def sameAsFull (L : Limits) (d : ByteArray) : Bool :=
  match front L d with
  | .error _ => false
  | .ok (mh, r) =>
    let strict := match TilePart.parseTileParts L mh r, fullTileParts L mh r with
      | .ok a, .ok b => a == b
      | .error a, .error b => a == b
      | _, _ => false
    let lenient := match Lenient.tileParts L mh r {}, fullLenient L mh r {} with
      | .ok (a, x), .ok (b, y) =>
        (a == b || a == b.map (·.trim true)) && x.total == y.total && x.regions == y.regions
      | .error a, .error b => a == b
      | _, _ => false
    strict && lenient

/-- The number of packet lengths that the bounded parsers count and hold after the last tile-part. -/
def lengths (L : Limits) (d : ByteArray) : Option (Nat × Nat) := do
  let (mh, r) ← (front L d).toOption
  let n := TilePart.numTiles mh.siz
  let c : TilePart.Ctx := { limits := L, csiz := mh.siz.csiz, numTiles := n, ppm := false }
  let (s, _) ← (Lenient.partLoopCap c r.remaining (.start n 0 mh.markers.size) r {}).toOption
  return (s.total, TilePart.gridPlt s.st.parts)

/-- Whether a stream was refused for this many packets. -/
def packets {α : Type} (v bound : Nat) : Except Error α → Bool
  | .error (.limitExceeded l .packets a b) => l.stage == .marker && a == v && b == bound
  | _ => false

/-- A `PLT` segment with index `z` and `n` lengths of one byte. -/
def plt (z n : Nat) : Seg := (Code.PLT, ⟨(Array.replicate (n + 1) 1).set! 0 z.toUInt8⟩)

/-- The limit on packet lengths. -/
def packetLengths : IO Nat := do
  let mut f := 0
  let lim (n : Nat) : Limits := { maxPackets := n }
  -- Intact streams with `n` lengths: at the limit, and one over.
  let one := plain 16 16 1 0 (zeros 1)
  let inPart (segs : List Seg) : ByteArray := build (one.part ({ · with segs }))
  let split := build { one with parts := (List.range 4).map fun i =>
    { tpsot := i, tnsot := 4, segs := [plt 1 5, plt 0 (i + 1)], data := if i = 0 then zeros 1 else .empty } }
  for (name, n, d) in [
      ("one segment", 40, inPart [plt 0 40]),
      ("many segments", 60, inPart ((List.range 20).map fun i => plt (19 - i) 3)),
      ("tile-parts of one tile", 30, split),
      ("three tiles", 42, build (three fun t => [plt 0 7, plt 1 (7 * t), com].take (t + 1)))] do
    let some h := (parse {} d).toOption | f := f + (← expect s!"{name}: parses" false); continue
    let n' := h.tiles.foldl (fun a t => a + t.tile.plt.size) 0
    f := f + (← expect s!"{name}: {n} lengths, found {n'}" (n' == n))
    f := f + (← expect s!"{name}: at the limit" (match parse (lim n) d, lenient (lim n) d with
      | .ok a, .ok (b, bad) => a.tiles == h.tiles && b.tiles == h.tiles && bad == 0
      | _, _ => false))
    f := f + (← expect s!"{name}: one over"
      (packets n (n - 1) (parse (lim (n - 1)) d) && packets n (n - 1) (lenient (lim (n - 1)) d)))
    for m in List.range (n + 2) do
      f := f + (← expect s!"{name}: limit {m}, as without the bound" (sameAsFull (lim m) d))
      f := f + (← expect s!"{name}: limit {m}, stored"
        ((lengths (lim m) d).any fun (count, held) => count == n && held ≤ m && (n ≤ m || held == 0)))
  -- Damaged streams, over the limit and not: the error of the strict parser and the tiles, regions and
  -- errors of the lenient one stay.
  let three' (change : List Seg → List Seg) : ByteArray :=
    build (three fun t => let l := [plt 0 6, plt 1 5]; if t = 1 then change l else l)
  let base := three fun _ => [plt 0 6, plt 1 5]
  let tile1 (g : Part → Part) : ByteArray :=
    build { base with parts := base.parts.map fun p => if p.isot = 1 then g p else p }
  for (name, d) in [
      ("repeated Zplt", three' (· ++ [plt 1 9])),
      ("repeated Zplt, no lengths", three' (· ++ [plt 0 0])),
      ("repeated Zppt", three' (· ++ [(Code.PPT, ba [0, 0]), (Code.PPT, ba [0, 0])])),
      ("unfinished length", three' (· ++ [(Code.PLT, ba [2, 0x81])])),
      ("empty PLT", three' (· ++ [(Code.PLT, .empty)])),
      ("bad marker after PLT", three' (· ++ [(Code.PPT, .empty)])),
      ("wrong TNsot", tile1 ({ · with tnsot := 3 })),
      ("bad tile index", tile1 ({ · with isot := 9 })),
      ("bad TPsot", tile1 ({ · with tpsot := 4 })),
      ("Psot too long", tile1 ({ · with psot := some 5000 })),
      ("no EOC", build { base with eoc := false })] do
    for m in List.range 45 do
      f := f + (← expect s!"{name}: limit {m}, as without the bound" (sameAsFull (lim m) d))
      f := f + (← expect s!"{name}: limit {m}, stored"
        ((lengths (lim m) d).any fun (count, held) => held ≤ m && (count ≤ m || held == 0)))
  -- Lenient decoding of a stream with too many lengths, all in the tile that loses them.
  let rep := build ((baseStream 1).part ({ · with segs := List.replicate 40 (plt 3 50) }))
  let samples (i : CodestreamImage) := i.comps.toList.map fun c => (List.range 256).map c.get?
  let run (L : Limits) := (decodeCodestreamLenient L rep).toOption.map fun o =>
    (samples o.image, o.damage.regions.toList)
  let good := (decodeCodestream {} (baseBytes 1)).toOption.map samples
  f := f + (← expect "2000 lengths with one Zplt decode under a limit of 100"
    (good.isSome && (run {}).map (·.1) == good && run {} == run (lim 100) &&
      (run {}).any (·.2.length == 1)))
  f := f + (← expect "2000 lengths with one Zplt: strict"
    (match parse (lim 100) rep with | .error e => !e.isLimit | .ok _ => false))
  -- Default limits: 33.5 million lengths in 33.5 MB. The parser without the bound held all of them.
  let some full := (parse {} (inPart [plt 0 1])).toOption | return f + 1
  let large := build { one with parts := (List.range 8).map fun i =>
    { tpsot := i, tnsot := 8, segs := (List.range 64).map (plt · 65532) } }
  let max := Limits.default.maxPackets
  f := f + (← expect "default: 33.5 million lengths" (full.tiles.size == 1 &&
    packets 33552384 max (parse {} large) && packets 33552384 max (lenient {} large)))
  f := f + (← expect "default: 33.5 million lengths, stored" (lengths {} large == some (33552384, 0)))
  return f

/-- Runs the suite. -/
def run : IO Nat := do
  let mut f ← packetLengths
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
