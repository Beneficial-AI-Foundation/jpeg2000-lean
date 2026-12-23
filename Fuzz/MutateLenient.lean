import Fuzz.Mutate

/-!
# Mutations that reach the repairs of the lenient decoder (task 9.26)

Plan.md §8.6; T.800 A.4 (tile-parts), A.6–A.7 (coding parameters, pointer segments), I.4 (box
lengths). Most mutations of `Fuzz/Mutate.lean` hit the main header, where every error is final in both
modes, or leave a wrong `Psot` behind that hides what was meant to be damaged. The mutations
here find the tile-parts of the input and change one of them, and correct the lengths around
the change (`Psot`, the `jp2c` box) unless the length is the target.

`synthetic` builds a header-only stream with many tiles whose totals are near the limits. Seed files
never come close to `maxCodeBlocks`, and task 9.22 was an escape of that limit.

Only the lenient mode uses this module: strict campaigns keep their cases.
-/

namespace Fuzz

/-- A tile-part. -/
structure TilePartSeg where
  /-- Offset of `SOT`. -/
  off : Nat
  /-- Offset behind `SOD`. -/
  body : Nat
  /-- End of the tile-part. -/
  stop : Nat
  deriving Inhabited

/-- The tile-parts of the codestream, and the offsets of the first `SOT` and of the first main-header
segment behind `SIZ`. -/
def scanParts (d : ByteArray) : Array TilePartSeg × Nat × Nat := Id.run do
  let (_, cs) := scan d
  let some start := cs | return (#[], d.size, d.size)
  let us := scanCodestream d start
  let mut ps := #[]
  let mut open_ : Option Nat := none
  let mut first := d.size
  for u in us do
    let m := byteAt d (u.off + 1)
    if m == 0x90 then
      if ps.isEmpty && open_.isNone then first := u.off
      open_ := some u.off
    if m == 0x93 then
      if let some o := open_ then
        let psot := be d (o + 6) 4
        let stop := if psot == 0 then d.size else min d.size (o + psot)
        ps := ps.push { off := o, body := u.off + 2, stop := max stop (u.off + 2) }
        open_ := none
  -- SOC, then SIZ
  return (ps, first, min d.size (start + 4 + be d (start + 4) 2))

/-- Replaces `a … b-1` by `ins` and adds the change of length to the `jp2c` box. -/
def replaceRange (d : ByteArray) (a b : Nat) (ins : ByteArray) : ByteArray := Id.run do
  let out := d.extract 0 a ++ ins ++ d.extract b d.size
  if byteAt d 0 == 0xFF then return out
  for u in (scanBoxes d).1 do
    if be d (u.off + 4) 4 == 0x6A703263 && u.off + 8 ≤ a then
      let old := be d u.off 4
      if old == 1 then return putBE out (u.off + 8) 8 (be d (u.off + 8) 8 + ins.size - (b - a))
      if old != 0 then return putBE out u.off 4 (old + ins.size - (b - a))
  return out

/-- Replaces `a … b-1` inside tile-part `p` and corrects its `Psot`. -/
def editPart (d : ByteArray) (p : TilePartSeg) (a b : Nat) (ins : ByteArray) : ByteArray :=
  let psot := be d (p.off + 6) 4
  let d := if psot == 0 then d else putBE d (p.off + 6) 4 (psot + ins.size - (b - a))
  replaceRange d a b ins

/-- `n` random bytes. -/
def randomBytes (n : Nat) : R ByteArray := do
  let mut out := ByteArray.empty
  for _ in [0:n] do out := out.push (← below 256).toUInt8
  return out

/-- The bytes of a big-endian number. -/
def beBytes (w v : Nat) : ByteArray := putBE ⟨Array.replicate w 0⟩ 0 w v

/-- A marker segment: `0xFF code`, the length, the body. -/
def segment (code : UInt8) (body : ByteArray) : ByteArray :=
  ⟨#[0xFF, code]⟩ ++ beBytes 2 (body.size + 2) ++ body

/-- The first segment `code` in `a … b-1` of the codestream units. -/
def findSegment (d : ByteArray) (code : Nat) : Option Seg :=
  (scan d).1.find? fun u => byteAt d u.off == 0xFF && byteAt d (u.off + 1) == code

/-- `Csiz`. -/
def csizOf (d : ByteArray) : Nat := match findSegment d 0x51 with
  | some u => be d (u.off + 38) 2
  | none => 1

/-- A component number as `COC`, `QCC`, `RGN` and `POC` write it. -/
def compNo (csiz c : Nat) : ByteArray := beBytes (if csiz < 257 then 1 else 2) c

/-- Damages bytes of a tile-part header without a change of length. -/
def partHeader (d : ByteArray) (p : TilePartSeg) : R (String × ByteArray) := do
  -- mostly behind the `SOT` segment
  let sot ← chance 1 4
  let lo := if sot || p.body ≤ p.off + 14 then p.off else p.off + 12
  let q ← between lo (p.body - 1)
  let k ← below 3
  let v ← if k == 0 then pure 255 else if k == 1 then below 256 else do
    let b ← below 8
    pure (byteAt d q ^^^ (1 <<< b))
  return (s!"parthdr@{q}={v}", putBE d q 1 v)

/-- Rewrites `Isot`, `TPsot` or `TNsot`. -/
def sotField (d : ByteArray) (p : TilePartSeg) (ps : Array TilePartSeg) : R (String × ByteArray) := do
  let (at_, w) ← pick #[(4, 2), (10, 1), (11, 1)]
  let off := p.off + at_
  let o ← pick ps
  let k ← below 6
  let v ← match k with
    | 0 => pure 0
    | 1 => pure (be d off w + 1)
    | 2 => pure (be d off w - 1)
    | 3 => pure (be d (o.off + at_) w)
    | 4 => pure (256 ^ w - 1)
    | _ => below 300
  return (s!"sot@{off}w{w}={v}", putBE d off w (v % 256 ^ w))

/-- Rewrites `Psot`. -/
def psotField (d : ByteArray) (p : TilePartSeg) : R (String × ByteArray) := do
  let old := p.stop - p.off
  let k ← below 8
  let v ← match k with
    | 0 => pure 0
    | 1 => pure (← between 1 14)
    | 2 => pure (old + (← between 1 40))
    | 3 => pure (old - (← between 1 40))
    | 4 => pure (p.body - p.off)
    | 5 => pure (d.size - p.off + (← below 3))
    | 6 => pure (← between 0x7FFFFFFF 0xFFFFFFFF)
    | _ => below (2 * old)
  let out := putBE d (p.off + 6) 4 v
  -- `Psot = 0` is an error only without `EOC`
  if v == 0 && (← chance 1 2) then return (s!"psot@{p.off}=0,no-eoc", replaceRange out (d.size - 2) d.size .empty)
  return (s!"psot@{p.off}={v}", out)

/-- Removes a tile-part, or everything behind it. -/
def dropPart (d : ByteArray) (p : TilePartSeg) : R (String × ByteArray) := do
  if ← chance 1 5 then
    return (s!"cutfrom@{p.off}", replaceRange d p.off d.size .empty)
  return (s!"droppart@{p.off}", replaceRange d p.off p.stop .empty)

/-- Copies a tile-part to another boundary, sometimes with another index or as the next part. -/
def dupPart (d : ByteArray) (p : TilePartSeg) (ps : Array TilePartSeg) : R (String × ByteArray) := do
  let to ← pick ps
  let near ← chance 1 2
  let pos := if near then p.stop else to.off
  let seg := d.extract p.off p.stop
  let seg ← match (← below 3) with
    | 0 => pure seg
    | 1 => pure (putBE seg 10 1 ((byteAt seg 10 + 1) % 256))
    | _ => do pure (putBE seg 4 2 (← below 8))
  return (s!"duppart@{p.off}->{pos}", replaceRange d pos pos seg)

/-- Splits a tile-part in two at a random place of its body, with the right or a wrong `TNsot`. -/
def splitPart (d : ByteArray) (p : TilePartSeg) : R (String × ByteArray) := do
  let at_ ← between p.body p.stop
  let tp := byteAt d (p.off + 10)
  let tn ← if ← chance 3 4 then pure 0 else below 4
  let sot := fun (len k : Nat) =>
    segment 0x90 (d.extract (p.off + 4) (p.off + 6) ++ beBytes 4 len ++ ⟨#[k.toUInt8, tn.toUInt8]⟩)
  let a := sot (at_ - p.off) tp ++ d.extract (p.off + 12) at_
  let b := sot (14 + (p.stop - at_)) (tp + 1) ++ ⟨#[0xFF, 0x93]⟩ ++ d.extract at_ p.stop
  return (s!"split@{at_},{tn}", replaceRange d p.off p.stop (a ++ b))

/-- Damages the packets of a tile-part. If the stream has `SOP` or `EPH` markers, half of the
positions are next to one, where a packet header is. -/
def packetBytes (d : ByteArray) (p : TilePartSeg) : R (String × ByteArray) := do
  if p.stop ≤ p.body then return ("packets(empty)", d)
  let n := p.stop - p.body
  let mut q ← between p.body (p.stop - 1)
  if ← chance 1 2 then
    for i in [q:min p.stop (q + 4000)] do
      if byteAt d i == 0xFF && (byteAt d (i + 1) == 0x91 || byteAt d (i + 1) == 0x92) then
        q := min (p.stop - 1) (i + (← below 12))
        break
  match (← below 5) with
  | 0 =>
    let b ← below 8
    return (s!"pkt-flip@{q}.{b}", putBE d q 1 (byteAt d q ^^^ (1 <<< b)))
  | 1 =>
    let v ← below 256
    return (s!"pkt-set@{q}={v}", putBE d q 1 v)
  | 2 =>
    let k ← between 1 (min 200 n)
    return (s!"pkt-del@{q}-{k}", editPart d p q (min p.stop (q + k)) .empty)
  | 3 =>
    let k ← between 1 20
    return (s!"pkt-ins@{q}+{k}", editPart d p q q (← randomBytes k))
  | _ =>
    let k ← between 1 (min 64 (p.stop - q))
    return (s!"pkt-noise@{q}+{k}", editPart d p q (q + k) (← randomBytes k))

/-- Cuts the end of a tile-part, with the right `Psot`: the last packets are missing. -/
def shortPart (d : ByteArray) (p : TilePartSeg) : R (String × ByteArray) := do
  let q ← between p.body p.stop
  return (s!"short@{q}", editPart d p q p.stop .empty)

/-- Segments that change the coding of one tile. Many make its parameters invalid, so that the
tile falls back to those of the main header. -/
def tileParams (d : ByteArray) (p : TilePartSeg) : R (String × ByteArray) := do
  let csiz := csizOf d
  let c := compNo csiz (← below csiz)
  let body := fun (code : Nat) => match findSegment d code with
    | some u => d.extract (u.off + 4) (u.off + u.len)
    | none => .empty
  let cod := body 0x52
  let qcd := body 0x5C
  -- the coding style of the main header for one component
  let coc := segment 0x53 (c ++ ⟨#[(byteAt cod 0 % 2).toUInt8]⟩ ++ cod.extract 5 cod.size)
  let qcc := segment 0x5D (c ++ qcd)
  let poc := fun (rs cs le re ce o : Nat) => segment 0x5F (beBytes 1 rs ++ compNo csiz cs ++
    beBytes 2 le ++ beBytes 1 re ++ compNo csiz ce ++ beBytes 1 o)
  let (name, seg) : String × ByteArray ← match (← below 10) with
    | 0 => pure ("coc2", coc ++ coc)
    | 1 => pure ("qcc2", qcc ++ qcc)
    | 2 => pure ("poc-comp", poc 0 csiz 1 1 (csiz + 1) 0)
    | 3 => do
      let l ← below 34
      pure (s!"cod-levels{l}", segment 0x52 (putBE cod 5 1 l))
    | 4 => do
      let l ← below 12
      let cod := putBE (cod.extract 0 10) 0 1 (byteAt cod 0 &&& 6)
      pure (s!"cod-flat{l}", segment 0x52 (putBE cod 5 1 l))
    | 5 => pure ("cod", segment 0x52 (putBE cod (← below cod.size) 1 (← below 256)))
    | 6 => pure ("coc", (← pick #[coc, putBE coc (← between 4 (coc.size - 1)) 1 (← below 256)]))
    | 7 => pure ("qcd", segment 0x5C (qcd.extract 0 (← between 1 (max 1 qcd.size))))
    | 8 => pure ("qcc", putBE qcc (← between 4 (qcc.size - 1)) 1 (← below 256))
    | _ => pure ("poc", poc (← below 4) (← below (csiz + 1)) (← below 20) (← between 1 8)
        (← below (csiz + 2)) (← below 6))
  let pos ← pick #[p.off + 12, p.body - 2]
  return (s!"tile-{name}@{pos}", editPart d p pos pos seg)

/-- Pointer segments: `PLT` and `PPT` in a tile-part, `PPM` in the main header. -/
def pointers (d : ByteArray) (p : TilePartSeg) (ps : Array TilePartSeg) (first : Nat) :
    R (String × ByteArray) := do
  let pos := p.body - 2
  match (← below 6) with
  | 0 => return (s!"plt2@{pos}", editPart d p pos pos (segment 0x58 ⟨#[0, 1]⟩ ++ segment 0x58 ⟨#[0, 2]⟩))
  | 1 =>
    let z ← below 3
    let s := segment 0x58 (⟨#[z.toUInt8]⟩ ++ (← randomBytes (← between 1 30)))
    return (s!"plt@{pos}", editPart d p pos pos s)
  | 2 =>
    let s := segment 0x61 (⟨#[0]⟩ ++ (← randomBytes (← between 1 40)))
    return (s!"ppt@{pos}", editPart d p pos pos s)
  | 3 =>
    let s := segment 0x61 (⟨#[1]⟩ ++ (← randomBytes 3))
    return (s!"ppt2@{pos}", editPart d p pos pos (s ++ s))
  | 4 =>
    -- headers of one byte move from the body to a `PPT`: with zero bits only, all packets are empty
    let s := segment 0x61 (⟨#[0]⟩ ++ ⟨Array.replicate (← between 1 60) 0⟩)
    return (s!"ppt0@{pos}", editPart d p pos pos s)
  | _ =>
    let n ← pick #[ps.size, ps.size, ps.size + 1, ps.size - 1, ps.size + 3]
    let mut b : ByteArray := ⟨#[0]⟩
    for _ in [0:min n 1000] do
      let k ← below 12
      let bytes ← if ← chance 1 2 then pure ⟨Array.replicate k 0⟩ else randomBytes k
      b := b ++ beBytes 4 k ++ bytes
    return (s!"ppm@{first}x{n}", replaceRange d first first (segment 0x60 b))

/-- Bytes between or behind the tile-parts, or a missing `EOC`. -/
def betweenParts (d : ByteArray) (p : TilePartSeg) : R (String × ByteArray) := do
  match (← below 4) with
  | 0 =>
    let k ← between 1 20
    return (s!"gap@{p.stop}+{k}", replaceRange d p.stop p.stop (← randomBytes k))
  | 1 => return (s!"eoc@{p.off}", replaceRange d p.off p.off ⟨#[0xFF, 0xD9]⟩)
  | 2 => return ("no-eoc", replaceRange d (d.size - 2) d.size .empty)
  | _ =>
    let n ← below (min 3000 d.size)
    return (s!"end-{n}", d.extract 0 (d.size - n))

/-- Wrong lengths of the boxes of a JP2 file, mostly of `jp2c`. -/
def boxLength (d : ByteArray) : R (String × ByteArray) := do
  let (bs, _) := scanBoxes d
  if byteAt d 0 == 0xFF || bs.isEmpty then return (← bitFlip d)
  let codestream := bs.filter fun b => be d (b.off + 4) 4 == 0x6A703263
  let b ← if codestream.isEmpty || (← chance 1 5) then pick bs else pick codestream
  let old := b.len
  match (← below 6) with
  | 0 => return (s!"box@{b.off}=0", putBE d b.off 4 0)
  | 1 => return (s!"box@{b.off}+", putBE d b.off 4 (old + (← between 1 5000)))
  | 2 => return (s!"box@{b.off}-", putBE d b.off 4 (old - (← between 1 (max 1 (old / 2)))))
  | 3 => return (s!"box@{b.off}max", putBE d b.off 4 0xFFFFFFFF)
  | 4 =>
    -- the 16-byte form, right or too long
    let more ← pick #[0, 1, 5000, 2 ^ 40]
    let hdr := beBytes 4 1 ++ d.extract (b.off + 4) (b.off + 8) ++ beBytes 8 (old + 8 + more)
    return (s!"xlbox@{b.off}+{more}", d.extract 0 b.off ++ hdr ++ d.extract (b.off + 8) d.size)
  | _ =>
    let n ← between 1 (max 1 (d.size / 2))
    return (s!"file-{n}", d.extract 0 (d.size - n))

/-- One mutation aimed at a repair. -/
def mutateRepair (d : ByteArray) : R (String × ByteArray) := do
  let (ps, first, _) := scanParts d
  if ps.isEmpty then return (← boxLength d)
  let p ← pick ps
  let k ← below 32
  if k < 3 then partHeader d p
  else if k < 6 then sotField d p ps
  else if k < 9 then psotField d p
  else if k < 11 then dropPart d p
  else if k < 13 then dupPart d p ps
  else if k < 15 then splitPart d p
  else if k < 19 then packetBytes d p
  else if k < 20 then shortPart d p
  else if k < 25 then tileParams d p
  else if k < 28 then pointers d p ps first
  else if k < 30 then betweenParts d p
  else boxLength d

/-- 1 … 3 mutations, a quarter of them from the strict mode. -/
def mutateLenient (d donor : ByteArray) : R (String × ByteArray) := do
  let n ← if ← chance 3 5 then pure 1 else between 2 3
  let mut d := d
  let mut desc : Array String := #[]
  for _ in [0:n] do
    let (s, d') ← if ← chance 1 4 then mutate1 d donor else mutateRepair d
    desc := desc.push s
    d := d'
  return (", ".intercalate desc.toList, d)

/-! ## Streams to compare the time with -/

/-- A sound stream that costs what the main header of `d` alone costs: the codestream up to the first
`SOT`, then tile 0 with empty packets. The other tiles are absent, which strict decoding accepts. A
mutation of `SIZ` can make the image a thousand times larger than that of the seed file; the time
of this stream shows it. (With `PPM` in the main header strict decoding refuses it.) -/
def soundTwin (d : ByteArray) : ByteArray := Id.run do
  let (ps, first, _) := scanParts d
  let some start := (scan d).2 | return .empty
  if ps.isEmpty then return .empty
  -- bytes behind the last packet are accepted
  let eph := match findSegment d 0x52 with
    | some u => byteAt d (u.off + 4) &&& 4 != 0
    | none => false
  let packet : Array UInt8 := if eph then #[0, 0xFF, 0x92] else #[0]
  let mut body := ByteArray.emptyWithCapacity 3000000
  for _ in [0:1000000] do
    for b in packet do body := body.push b
  return d.extract start first ++
    segment 0x90 (beBytes 2 0 ++ beBytes 4 (14 + body.size) ++ ⟨#[0, 1]⟩) ++ ⟨#[0xFF, 0x93]⟩ ++ body ++
    ⟨#[0xFF, 0xD9]⟩

/-! ## Streams near the limits -/

/-- A stream of empty tiles, some with parameters that make lenient decoding leave them out. The main
header has many decomposition levels and the tiles have few, or the other way round. The number of
tile-component-resolutions, tile-parts or markers is often near a limit. `tight` chooses the size.

The third value is a sound stream with the same grid and the same coding of every tile, for a time to
compare with: tiles that lenient decoding leaves out are absent, and the others have empty packets. -/
def synthetic (tight : Bool) : R (String × ByteArray × ByteArray) := do
  let csiz ← if tight then between 1 4 else pick #[1, 3, 64, 300, 2000, 16000]
  -- so many tiles that `tiles × csiz × 33` is up to about four times `maxCodeBlocks`
  let most := if tight then 256 else min 4000 (4 * 4194304 / (33 * csiz) + 1)
  let tiles ← between 1 most
  let cols ← between 1 (min tiles (if tight then 256 else 4000))
  let rows := tiles / cols
  let side ← pick (if tight then #[1, 1, 2, 5, 16, 64] else #[1, 1, 2, 5, 16, 128])
  let siz := beBytes 2 0 ++ beBytes 4 (cols * side) ++ beBytes 4 (rows * side) ++ beBytes 8 0 ++
    beBytes 4 side ++ beBytes 4 side ++ beBytes 8 0 ++ beBytes 2 csiz ++
    (List.range csiz).foldl (fun b _ => b ++ ⟨#[7, 1, 1]⟩) .empty
  let layers ← pick (if tight then #[1, 1, 1, 16] else #[1, 1, 1, 16, 200])
  -- code-blocks of 64 × 64 or 4 × 4, precincts of the largest size or of 2 × 2
  let cb ← pick #[4, 4, 0]
  let fine ← chance 1 4
  let codOf := fun (fine : Bool) (layers levels : Nat) => segment 0x52
    (⟨#[if fine then 1 else 0, 0]⟩ ++ beBytes 2 layers ++ ⟨#[0, levels.toUInt8, cb, cb, 0, 1]⟩ ++
      ⟨if fine then Array.replicate (levels + 1) 0x11 else #[]⟩)
  let cod := codOf fine layers
  let top := if tight then 8 else 32
  let mainLevels ← pick #[top, top, top - 1, 0, 2]
  let tileLevels ← pick #[0, 0, 1, top]
  -- one derived step size (9/7 is not needed: the style only sets the number of values)
  let qcd := segment 0x5C ⟨#[0x41, 0xF8, 0]⟩
  let badPoc := segment 0x5F
    (beBytes 1 0 ++ compNo csiz csiz ++ beBytes 2 1 ++ beBytes 1 1 ++ compNo csiz (csiz + 1) ++ beBytes 1 0)
  let coc := segment 0x53 (compNo csiz (csiz - 1) ++ ⟨#[0, tileLevels.toUInt8, 4, 4, 0, 1]⟩)
  let bad := (← pick #[badPoc, coc ++ coc])
  -- of eight tiles so many are left out, so many are absent
  let out ← pick #[0, 1, 4, 7, 8]
  let absent ← pick #[0, 0, 0, 1, 7]
  let parts ← pick (if tight then #[1, 1, 1, 2, 5, 16] else #[1, 1, 1, 2])
  let extra ← pick #[0, 0, 0, 1, 4, 20]
  let skipped ← pick #[0, 0, 1, 8]
  -- empty packets, one zero byte each, or no data; `fine` has more packets than this
  let packets := csiz * (tileLevels + 1) * layers
  let full := (← chance 1 2) && packets * tiles ≤ 2000000
  let mut data := ByteArray.empty
  let mut soundData := ByteArray.empty
  -- without data lenient decoding stops at the first packet of a tile
  let soundLayers := if full then layers else 1
  let part := fun (t k : Nat) (hdr body : ByteArray) => segment 0x90
      (beBytes 2 t ++ beBytes 4 (14 + hdr.size + body.size) ++ beBytes 1 k ++ beBytes 1 0) ++ hdr ++
      ⟨#[0xFF, 0x93]⟩ ++ body
  let zeros := fun (n : Nat) => (⟨Array.replicate n 0⟩ : ByteArray)
  let mut coms := ByteArray.empty
  for _ in [0:extra] do coms := coms ++ segment 0x64 ⟨#[0, 0]⟩
  for t in [0:cols * rows] do
    if (← below 8) < absent then continue
    let isOut := (← below 8) < out
    if !isOut && soundData.size < 16000000 then
      soundData := soundData ++ part t 0 (codOf false soundLayers tileLevels)
        (zeros (csiz * (tileLevels + 1) * soundLayers))
    for k in [0:parts] do
      -- a tile-part out of order is skipped, with its markers
      if (← below 8) < skipped then data := data ++ part t (k + 7) coms .empty
      let hdr := if k == 0 then cod tileLevels ++ (if isOut then bad else .empty) else .empty
      data := data ++ part t k (hdr ++ coms) (if full && k == 0 then zeros packets else .empty)
  -- a main header without a tile-part is an error
  if soundData.isEmpty then soundData := part 0 0 .empty (zeros (csiz * (mainLevels + 1) * soundLayers))
  let stream := fun (cod data : ByteArray) =>
    ⟨#[0xFF, 0x4F]⟩ ++ segment 0x51 siz ++ cod ++ qcd ++ data ++ ⟨#[0xFF, 0xD9]⟩
  return (s!"synthetic {cols}x{rows} tiles of {side}, {csiz} comps, levels {mainLevels}/{tileLevels}, layers {layers}, blocks {cb}, fine {fine}, data {full}, parts {parts}, com {extra}, out {out}/8, absent {absent}/8, skipped {skipped}/8",
    stream (cod mainLevels) data, stream (codOf false soundLayers mainLevels) soundData)

end Fuzz
