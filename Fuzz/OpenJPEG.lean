import JPEG2000.Image
import Spec.Decode
import Fuzz.Mutate

/-!
# Emulation of OpenJPEG 2.5.3 on reversible components (tasks 9.11, 9.24, 9.27)

Plan.md §8.2 (differential testing), §8.6 (fuzzing). T.800 A.6 (marker segments and their
precedence), B.12 (progressions), D.6 (bypass), F.3 (inverse 5/3), H.1 (ROI).

`docs/fuzz-findings.md` explains the ways in which OpenJPEG 2.5.3 departs from us on reversible
components. `emulate` is our own decoder with exactly those changes, each behind a switch of
`Quirks`. A disagreement is *known* only when

* the emulation without changes gives every sample of **our** output, and
* the emulation with every change that the stream can trigger gives every sample of
  **OpenJPEG's**: OpenJPEG always has all of these behaviours, so no choice is left.

Comparison is exact with one exception, `near`: a component that is 5/3 for us and 9/7 for OpenJPEG,
because it dropped the COC (group D), may differ by 1.

A stream that merely looks like a known group but differs in any other way is new. The names of
the OpenJPEG functions are those of commit `210a8a56` (`docs/differential.md`).
-/

namespace Fuzz

open JPEG2000

/-- PGX bytes of `w × h` samples, as OpenJPEG writes them. -/
def pgxOf (signed : Bool) (depth w h : Nat) (get : Nat → Option Int) : ByteArray := Id.run do
  let bps := min (Header.bytesPerSample depth) 4
  let hdr := s!"PG ML {if signed then "-" else "+"} {depth} {w} {h}\n"
  let mut out := ByteArray.emptyWithCapacity (hdr.utf8ByteSize + w * h * bps)
  out := out.append hdr.toUTF8
  for i in [0:w * h] do
    let v : UInt32 := (Int32.ofInt ((get i).getD 0)).toUInt32
    if bps == 4 then out := out.push (v >>> 24).toUInt8 |>.push (v >>> 16).toUInt8
    if bps ≥ 2 then out := out.push (v >>> 8).toUInt8
    out := out.push v.toUInt8
  return out

/-! ## The changes -/

/-- The changes that turn our decoder into OpenJPEG 2.5.3. -/
structure Quirks where
  /-- Group A: the ROI threshold is applied to `2m + 2^l` instead of `m`, and background bits at or
  above plane `Mb` are kept. -/
  roi : Bool := false
  /-- Group B: tiles without tile-parts are 0 instead of the DC offset. -/
  blank : Bool := false
  /-- Group C: the inverse 5/3 of a lone odd sample halves towards zero instead of down. -/
  lone : Bool := false
  /-- Group D: main COC and POC segments before the main COD, and main QCC segments before the
  main QCD, lose their effect. -/
  order : Bool := false
  /-- Group E: a tile-component ends at the highest resolution for which its progression has a
  packet, and that smaller image is written at its own coordinates. -/
  short : Bool := false
  /-- Group F: with bypass and an ROI shift `s`, the raw passes start `s` bit-planes late. -/
  bypass : Bool := false
  /-- Group G: a POC entry with `CEpoc = 0` describes no packet, and the entries of a tile-part
  follow those of the main header instead of replacing them. -/
  poc : Bool := false
  deriving Repr, DecidableEq

/-- The letters of the groups whose changes are on, as `A+B`. -/
def Quirks.name (k : Quirks) : String :=
  let all := [("A", k.roi), ("B", k.blank), ("C", k.lone), ("D", k.order), ("E", k.short),
    ("F", k.bypass), ("G", k.poc)]
  "+".intercalate (all.filterMap fun (n, b) => if b then some n else none)

/-! ### A: the ROI threshold -/

/-- Reversible dequantisation as `opj_t1_clbl_decode_processor` does it: OpenJPEG holds
`x = 2m + 2^l` (`l` the last decoded plane), unshifts it when `x ≥ 2^s`, then halves it. -/
def opjRevCoeff (s : Nat) (v : Int32) (l : Nat) : Int32 × Bool :=
  let m := v.toInt.natAbs
  if m == 0 then (0, true) else
  let x := 2 * m + 2 ^ l
  let r : Int := ((if 2 ^ s ≤ x then x / 2 ^ s else x) / 2 : Nat)
  (Int32.ofInt (if v < 0 then -r else r), true)

/-- `Quant.dequantBlock` for a reversible band with `opjRevCoeff`. -/
def opjDequant (dst : Bytes.Plane) (tc : Header.Rect) (nl r : Nat) (b : Tier2.Geometry.Band)
    (cb : Header.Rect) (q : Spec.Quant.BandQuant) (o : Tier1.CodeBlockOut) : Bytes.Plane × Bool :=
  let band := Tier2.Geometry.bandRect tc (Tier2.Geometry.bandLevel nl r) b
  let (ox, oy) := Quant.bandOrigin tc nl r b
  Quant.blockRows (opjRevCoeff q.roiShift) o (ox + (cb.x0 - band.x0)) (oy + (cb.y0 - band.y0))
    o.plane.height 0 dst true

/-! ### F: bypass with ROI -/

/-- The code-block style in which OpenJPEG decodes the segment that starts with pass `i`.
`opj_t1_decode_cblk` chooses raw or MQ once per segment, raw when `bpno_plus_one ≤ numbps − 4`.
Here `bpno_plus_one = s + numbps − ⌊(i + 2) / 3⌋` counts the `s` planes of the ROI shift and
`numbps` does not, so no pass before `10 + 3s` is raw. -/
def opjStyle (m : Tier1.Style) (s i : Nat) : Tier1.Style :=
  if i < 10 + 3 * s then { m with bypass := false } else m

/-- `Tier1.runSegs` with `opjStyle`: `k` segments from number `j`, the first of which starts with
pass `i`. -/
def opjRunSegs (m : Tier1.Style) (s : Nat) (g : Tier1.Geo) (K : Nat) (data : ByteArray)
    (segs : Array Tier1.Seg) : Nat → Nat → Tier1.St → Nat → Tier1.St
  | 0, _, st, _ => st
  | k + 1, j, st, i =>
    let sg := segs.getD j default
    let m' := opjStyle m s i
    let st := Tier1.startSegment m' data st i sg
    let (st, _) := Tier1.runPassesM m' g K sg.passes st 0 i
    opjRunSegs m s g K data segs k (j + 1) st (i + sg.passes)

/-- `Assemble.decodeBlock` for a style with bypass and an ROI shift. Tier-2 is not affected
(`opj_t2_init_seg` counts passes), so the segments are ours and are checked as ours. -/
def opjDecodeBlock (data : ByteArray) (p : Header.CompParams) (r : Nat) (b : Tier2.Geometry.Band)
    (cb : Tier2.Packet.CodeBlock) : Except Error Tier1.CodeBlockOut := do
  let m := Tier1.Style.ofByte p.cbStyle
  if !m.bypass || p.roiShift == 0 then return ← Assemble.decodeBlock data p r b cb
  let w := cb.geom.rect.width
  let h := cb.geom.rect.height
  let (buf, segs) := Assemble.tier1Input data cb
  let K := Tier2.Packet.bandMb p r b + p.roiShift - (if cb.included then cb.zeroBitPlanes else 0)
  let segs := Tier1.clampSegs segs K
  Tier1.validateSegs buf segs w h m K
  let g : Tier1.Geo :=
    { w, h, st := w + 2, zc := Tier1.zcFor b, hzc := Tier1.zcFor_size b }
  let n := (w + 2) * (h + 2)
  let st := opjRunSegs m p.roiShift g K buf segs segs.size 0
    { mq := MQ.Dec.init buf 0 0 MQ.tier1Contexts, flags := .replicate n 0, mags := .replicate n 0 } 0
  return { plane := Tier1.fillRows g st.flags st.mags h (Bytes.Plane.zero w h) 0, flags := st.flags,
           codedPlanes := K, numPasses := Tier1.segsPasses segs }

/-! ### D: the order of the main marker segments -/

/-- Position of the first marker `code` of the main header (0 if absent). -/
def markerPos (h : Header.Header) (code : UInt16) : Nat :=
  ((h.main.markers.find? (·.code == code)).map (·.pos)).getD 0

/-- The QCD segment `q` without quantisation, with exponents 0 up to the largest number of
sub-bands (97, A.6.4): `opj_j2k_read_SQcd_SQcc` sets the exponents it reads, and the others keep the
0 they were allocated with. Any other segment is unchanged. -/
def padQcd (q : ByteArray) : ByteArray :=
  if q.size < 5 || q.size ≥ 102 || q[4]?.getD 0 &&& 0x1F != 0 then q else
  q.extract 0 2 ++ ⟨#[0, 100]⟩ ++ q.extract 4 q.size ++ ⟨Array.replicate (102 - q.size) 0⟩

/-- Drops the main COC segments before the main COD and the main QCC segments before the main
QCD: `opj_j2k_read_cod` and `opj_j2k_read_qcd` copy their parameters to every component
(`opj_j2k_copy_tile_component_parameters`, `opj_j2k_copy_tile_quantization_parameters`).
Without a COC a component can have more levels than the QCD has exponents, which our parser refuses
and OpenJPEG does not (`padQcd`). After an early QCC the missing exponents are not 0 but
those of the QCC, so then the QCD stays as it is. -/
def dropEarly (h : Header.Header) (cs : ByteArray) : ByteArray := Id.run do
  let cod := markerPos h 0xFF52
  let qcd := markerPos h 0xFF5C
  let coc := h.main.markers.any fun m => m.code == 0xFF53 && m.pos < cod
  let qcc := h.main.markers.any fun m => m.code == 0xFF5D && m.pos < qcd
  let mut out := cs
  for m in h.main.markers.reverse do
    let stop := m.pos + m.len
    if (m.code == 0xFF53 && m.pos < cod) || (m.code == 0xFF5D && m.pos < qcd) then
      out := cut out m.pos stop
    else if m.code == 0xFF5C && coc && !qcc then
      out := out.extract 0 m.pos ++ padQcd (out.extract m.pos stop) ++ out.extract stop out.size
  return out

/-- Number of entries in the main POC segments before the main COD. -/
def earlyPocEntries (h : Header.Header) : Nat :=
  let cod := markerPos h 0xFF52
  let early := (h.main.markers.filter fun m => m.code == 0xFF5F && m.pos < cod).size
  (h.main.poc.extract 0 early).foldl (fun n p => n + p.entries.size) 0

/-! ### D and G: the POC entries -/

/-- The POC entries of the tile `t` as OpenJPEG has them; `main` are those of the main header.
* The first `early` main entries get no layer: `opj_j2k_read_poc` clamps `LYEpoc` to the number of
  layers read so far, which is 0 before the COD.
* With `poc`, a tile's own entries follow the main ones, which the tile has inherited
  (`opj_j2k_copy_default_tcp_and_create_tcd`), and `CEpoc = 0` is taken literally. -/
def opjPocs (early : Nat) (poc : Bool) (main : Array Marker.PocEntry) (t : Header.TileParams) :
    Array Marker.PocEntry :=
  let own := (Header.tileSegs t.tile).poc
  if !own.isEmpty && !poc then own else
  let main := main.mapIdx fun i e => if i < early then { e with layerEnd := 0 } else e
  (main ++ own).map fun e => if poc && e.compEndRaw == 0 then { e with layerEnd := 0 } else e

/-- The tile `t` with the entries `opjPocs`. -/
def opjTile (early : Nat) (poc : Bool) (h : Header.Header) (t : Header.TileParams) :
    Header.TileParams :=
  if early == 0 && !poc then t else
  { t with coding := { t.coding with poc := opjPocs early poc h.defaults.poc t } }

/-- `opjTile` on every tile of the header. -/
def opjTiles (early : Nat) (poc : Bool) (h : Header.Header) : Header.Header :=
  { h with tiles := h.tiles.map (opjTile early poc h) }

/-! ### C and E: the inverse 5/3 -/

/-- Writes a cell in place; out of range it does nothing. (`(p.set? i v).getD p` would copy the
plane each time.) -/
@[inline] def put (p : Bytes.Plane) (i : Nat) (v : Int32) : Bytes.Plane :=
  if h : i < p.width * p.height then p.set i v h else p

/-- One line of the inverse 5/3 (F.3.6, F.3.8.1) in `Int32`: `n` cells from index `at0` with
stride `st`, low-pass half first, that start at coordinate `i0`. With `lone`, a single cell at an
odd coordinate is divided by 2 towards zero (`opj_idwt53_h`, `opj_idwt53_v`), else down. -/
def lineInv (lone : Bool) (i0 n at0 st : Nat) (a : Array Int32) : Array Int32 := Id.run do
  let get := fun (a : Array Int32) (k : Nat) => a.getD (at0 + k * st) 0
  if n == 1 then
    if i0 % 2 == 0 then return a
    let v := get a 0
    return a.setIfInBounds at0 (if lone then v / 2 else v >>> 1)
  let par := i0 % 2
  let lows := (n + 1 - par) / 2
  -- interleave: position `j` of the line holds a low-pass cell when `i0 + j` is even
  let mut x := (Array.range n).map fun j =>
    if (j + par) % 2 == 0 then get a ((j + par) / 2 - par) else get a (lows + (j + par) / 2)
  let mirror := fun (j : Int) =>
    let j := j.natAbs
    if j < n then j else 2 * (n - 1) - j
  for j in [0:n] do
    if (j + par) % 2 == 0 then
      x := x.modify j (· - ((x.getD (mirror (j - 1)) 0 + x.getD (mirror (j + 1)) 0 + 2) >>> 2))
  for j in [0:n] do
    if (j + par) % 2 == 1 then
      x := x.modify j (· + ((x.getD (mirror (j - 1)) 0 + x.getD (mirror (j + 1)) 0) >>> 1))
  let mut a := a
  for j in [0:n] do a := a.setIfInBounds (at0 + j * st) (x.getD j 0)
  return a

/-- `opj_dwt_decode_tile`: the inverse 5/3 of the tile-component `rc` with `nl` levels, stopped at
resolution `top`. The result keeps the layout of the input: the image of resolution `top` is its
top-left part. -/
def opjIdwt (lone : Bool) (p : Bytes.Plane) (rc : Header.Rect) (nl top : Nat) :
    Bytes.Plane := Id.run do
  let mut a := (Array.range (p.width * p.height)).map fun i => (p.get? i).getD 0
  for r in [1:top + 1] do
    let q := Assemble.reduceRect rc (nl - r)
    for y in [0:q.height] do a := lineInv lone q.x0 q.width (y * p.width) 1 a
    for x in [0:q.width] do a := lineInv lone q.y0 q.height x p.width a
  let mut out := p
  for i in [0:a.size] do out := put out i (a.getD i 0)
  return out

/-- The highest resolution of component `c` that has a packet in the progression of the tile
(0 if none): `resno_decoded` of `opj_t2_decode_packets`. Packets count whether or not the
tile-part still has data for them. -/
def topRes (g : Progression.Layout) (cd : Header.Coding) (c : Nat) : Nat := Id.run do
  let mut top := 0
  for v in Progression.volumes g cd.progression cd.poc do
    if 0 < v.le g && v.compStart ≤ c && c < v.ce g then
      for r in [v.resStart:min (v.re g) (g.levels c + 1)] do
        if 0 < g.numPrecincts c r then top := max top r
  return top

/-- The tiles in the order in which OpenJPEG decodes them (`opj_j2k_read_tile_header`): a tile with
a known number of tile-parts at its last one, the others by index at the end. -/
def decodeOrder (h : Header.Header) : Array Nat :=
  let key := fun (t : Header.TileParams) =>
    match t.tile.parts.find? fun p => p.sot.tpsot.toNat + 1 == t.tile.tnsot with
    | some p => (0, p.pos)
    | none => (1, t.index)
  let ks := h.tiles.map fun t => (key t, t.index)
  (ks.qsort fun a b => a.1.1 < b.1.1 || (a.1.1 == b.1.1 && a.1.2 < b.1.2)).map (·.2)

/-- `opj_j2k_update_image_data`: copies `src`, the top-left part of which is the image `r` of a
tile-component, into the component plane `dst` that starts at `(x0, y0)`. What lies outside the
plane is dropped; an image that ends before the plane begins is an error. -/
def opjCopy (dst src : Bytes.Plane) (r : Header.Rect) (x0 y0 : Nat) : Except Error Bytes.Plane := do
  if r.x1 < x0 || r.y1 < y0 then
    throw (.malformed Assemble.loc "OpenJPEG rejects the tile position")
  let mut dst := dst
  for y in [max r.y0 y0:min r.y1 (y0 + dst.height)] do
    for x in [max r.x0 x0:min r.x1 (x0 + dst.width)] do
      let v := (src.get? ((y - r.y0) * src.width + (x - r.x0))).getD 0
      dst := put dst ((y - y0) * dst.width + (x - x0)) v
  return dst

/-! ## The decoder -/

/-- Our decoder with the quirks `k`, reversible components only (others stay 0): the skeleton
`Spec.Decode.codestreamWith` with the stages of the compact decoder. -/
def emulate (k : Quirks) (L : Limits) (h : Header.Header) (cs : ByteArray) :
    Except Error DecodedImage := do
  let early := if k.order then earlyPocEntries h else 0
  let cs := if k.order then dropEarly h cs else cs
  let zero := Bytes.Plane.zero 0 0
  let recon := fun (tops : Array Nat) (tc : Tier2.Geometry.TileCompGeom) d F r
      (cp : Nat × Array (Array Tier2.Packet.PrecinctOut)) =>
    if tc.params.transform == .reversible53 then
      Spec.Decode.tileCompWith (Bytes.Plane.zeroChecked L Assemble.loc)
        (if k.bypass then opjDecodeBlock cs else Assemble.decodeBlock cs)
        (fun pl rc nl r b cb q F o =>
          if k.roi && q.roiShift > 0 then pure (opjDequant pl rc nl r b cb q o)
          else Quant.dequantBlock pl rc nl r b cb q F o)
        (fun _ pl rc nl sat =>
          if k.lone || k.short then
            pure (opjIdwt k.lone pl rc nl (if k.short then tops.getD cp.1 nl else nl), sat)
          else return (← DWT53.idwt53 pl rc nl, sat)) tc d F r cp.2
    else do return (← Bytes.Plane.zeroChecked L Assemble.loc tc.rect.width tc.rect.height, 0)
  let tile := fun (h : Header.Header) t (tcb : Option Tier2.Packet.TileCodeBlocks) => do
    if k.blank && tcb.isNone then return { tile := t, comps := #[], saturated := 0 }
    let (g, coding) ← Progression.Layout.ofHeader (opjTiles early k.poc h) t
    let tops := (Array.range g.numComps).map (topRes g coding)
    let o ← Spec.Decode.tileWith
      (fun t comps sat => ({ tile := t, comps, saturated := sat } : Assemble.TileOut)) (recon tops)
      (fun (x : Tier2.Packet.TileCodeBlocks) c => (c, x.comps.getD c #[])) (0, #[]) zero
      (fun rev pls => if rev then Assemble.inverseMct true pls else pure pls)
      (fun comp _ F => MCT.DcShift.make comp.signed comp.depth.toNat F)
      (fun dc rev pl => if rev then MCT.dcShiftClampRev dc pl else pl) L h t 0 tcb
    if !k.short || tcb.isNone then return o
    return { o with comps := o.comps.mapIdx fun c (r, p) =>
      (Assemble.reduceRect r (g.levels c - tops.getD c 0), p) }
  let (h', info, zeros, outs, sat) ← Spec.Decode.codestreamWith
    (fun L h data tp hs n =>
      Tier2.Headers.decodeWithStream L (opjTiles early k.poc h) data (opjTile early k.poc h tp) hs n)
    (·.passes) tile (·.saturated) (fun ps => (ps, #[])) (fun _ st o => pure (st.1, st.2.push o))
    (fun h info st sat => (h, info, st.1, st.2, sat)) L cs 0
  -- the images of group E can overlap, so the order of the tiles matters
  let first := outs.filter fun o => !h'.tiles.any (·.index == o.tile)
  let mut planes := zeros
  for o in first ++ (decodeOrder h').filterMap (fun t => outs.find? (·.tile == t)) do
    for c in [0:o.comps.size] do
      let (r, p) := o.comps.getD c (default, zero)
      let dc := info.getD c default
      let dst := planes.getD c zero
      planes := planes.setIfInBounds c zero
      planes := planes.setIfInBounds c (← opjCopy dst p r dc.x0 dc.y0)
  return { header := h', reduce := 0,
           comps := info.zipWith (fun m p => { m with plane := p }) planes,
           saturatedBlocks := sat }

/-! ## Known disagreements -/

/-- Some reversible tile-component has a level whose rows or columns are one sample at an odd
position, so that group C is possible. -/
def loneOdd (h : Header.Header) : Bool :=
  h.tiles.any fun t => (List.range t.coding.comps.size).any fun c =>
    let p := t.coding.comps.getD c default
    let r := t.compRects.getD c default
    p.transform == .reversible53 && (List.range p.levels).any fun k =>
      let q := Assemble.reduceRect r k
      (q.width == 1 && q.x0 % 2 == 1) || (q.height == 1 && q.y0 % 2 == 1)

/-- Some reversible component of a tile has no packet for its highest resolution, so that group E
is possible. -/
def endsEarly (h : Header.Header) : Bool :=
  h.tiles.any fun t => match Progression.Layout.ofHeader h t.index with
    | .error _ => false
    | .ok (g, coding) => (List.range g.numComps).any fun c =>
      (g.comp c).params.transform == .reversible53 && topRes g coding c < g.levels c

/-- Every change of OpenJPEG that the stream can trigger. -/
def possibleQuirks (h : Header.Header) (cs : ByteArray) : Quirks :=
  let early := earlyPocEntries h
  let order := 0 < early || (dropEarly h cs).size != cs.size
  -- a dropped COC changes the number of levels, so group E is decided on the changed header
  let h' := if order then ((Header.parse Limits.default (dropEarly h cs)).toOption.getD h) else h
  let isRoi := fun (p : Header.CompParams) =>
    p.transform == .reversible53 && 0 < p.roiShift && p.roiShift < 31
  let isBypass := fun (p : Header.CompParams) => isRoi p && (Tier1.Style.ofByte p.cbStyle).bypass
  let poc := h'.tiles.any fun t =>
    opjPocs early true h'.defaults.poc t != opjPocs early false h'.defaults.poc t
  { roi := h.tiles.any (·.coding.comps.any isRoi)
    blank := h.tiles.size < TilePart.numTiles h.siz
    lone := loneOdd h || loneOdd h'
    order
    short := endsEarly (opjTiles early poc h')
    bypass := h'.tiles.any (·.coding.comps.any isBypass)
    poc }

/-- The component `c` is 9/7 in the main header and in every tile. -/
def irreversibleComp (h : Header.Header) (c : Nat) : Bool :=
  let irr := fun (cd : Header.Coding) =>
    (cd.comps[c]?).any fun (p : Header.CompParams) => p.transform == .irreversible97
  irr h.defaults && h.tiles.all (irr ·.coding)

/-- Two PGX images with the same header, `n` samples of `bps` bytes, of which no two
differ by more than 1. -/
def near (signed : Bool) (bps n : Nat) (a b : ByteArray) : Bool :=
  let start := a.size - n * bps
  let sample := fun (x : ByteArray) (i : Nat) =>
    let v := (List.range bps).foldl (fun v j => v * 256 + (x[start + i * bps + j]?.getD 0).toNat) 0
    if signed && v ≥ 2 ^ (8 * bps - 1) then (v : Int) - 2 ^ (8 * bps) else v
  a.size == b.size && a.extract 0 start == b.extract 0 start &&
    Nat.all n fun i _ => (sample a i - sample b i).natAbs ≤ 1

/-- The samples of the components with `rev` (PGX bytes) under the quirks `k` are `want`.

A dropped COC (group D) can leave a component that is 5/3 for us as 9/7 for OpenJPEG. `emulate` has
no 9/7, so our public decoder decodes the stream without the COC, and since OpenJPEG computes in
`float` and we in fixed point, its samples may differ from `want` by 1 (`near`). The other changes are
not applied to such a component: a stream that needs them there is not recognised. -/
def gives (L : Limits) (h : Header.Header) (cs : ByteArray) (rev : Nat → Bool)
    (want : Array ByteArray) (k : Quirks) : Bool :=
  match emulate k L h cs with
  | .error _ => false
  | .ok d =>
    let isIrr := fun c => k.order && rev c && irreversibleComp d.header c
    let irr := if (List.range want.size).any isIrr then
      (decodeCodestream L (dropEarly h cs)).toOption else none
    d.comps.size == want.size && (List.range want.size).all fun c =>
      let theirs := want.getD c .empty
      if !rev c then true
      else if isIrr c then
        match irr.bind (·.comps[c]?) with
        | none => false
        | some x => near x.signed (min (Header.bytesPerSample x.depth) 4) (x.width * x.height)
            (pgxOf x.signed x.depth x.width x.height x.get?) theirs
      else
        let x := d.comps.getD c default
        pgxOf x.signed x.depth x.width x.height (fun i => (x.plane.get? i).map Int32.toInt) == theirs

/-- The known group (or combination of groups) that explains why `theirs` differs from `ours`
(PGX bytes per component), if any. Only components with `rev` are compared; the caller has
checked the headers of the others. The emulation with all possible changes must give `theirs`;
the name then leaves out every change that is not needed for that. -/
def knownGroup (L : Limits) (h : Header.Header) (cs : ByteArray) (rev : Nat → Bool)
    (ours theirs : Array ByteArray) : Option String :=
  let all := possibleQuirks h cs
  if all == {} || !gives L h cs rev ours {} || !gives L h cs rev theirs all then none else
  let drop := fun (k : Quirks) (off : Quirks → Quirks) =>
    if off k != k && gives L h cs rev theirs (off k) then off k else k
  let k := drop all ({ · with roi := false })
  let k := drop k ({ · with bypass := false })
  let k := drop k ({ · with blank := false })
  let k := drop k ({ · with lone := false })
  let k := drop k ({ · with order := false })
  let k := drop k ({ · with short := false })
  let k := drop k ({ · with poc := false })
  some k.name

end Fuzz
