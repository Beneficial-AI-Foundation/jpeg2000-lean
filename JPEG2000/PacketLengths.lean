import JPEG2000.TilePart

/-!
# Bounded storage of `PLT` packet lengths (Plan.md §3 rules 1–3, §4 S3; T.800 A.7.3)

`TilePart.assembleTiles` checks the number of packet lengths in the `PLT` segments against
`Limits.maxPackets` when all tile-parts have been read. A length takes one byte of input and eight or
more bytes of memory, so the lengths must not all be kept until then (task 9.25).

The compiled parser counts the lengths while it reads. As soon as the count passes `maxPackets` it
empties the lists read so far and stores no more: each `PLT` segment keeps only its index `Zplt`. The
count goes on, for every tile, and the check at the end uses it in place of the lists. So the refusal
names the same number at the same position, and a repeated `Zplt` is found as before.
`parseTileParts_eq_fast` proves that no result and no error changes. The lenient parser
(`JPEG2000/Lenient.lean`) runs the same functions.
-/

namespace JPEG2000.TilePart

open JPEG2000 JPEG2000.Bytes JPEG2000.Marker

/-! ## Counting and dropping -/

/-- Packet lengths that a header segment stores. -/
def TileSegment.pltCount : TileSegment → Nat
  | .plt p => p.lengths.size
  | _ => 0

/-- A `PLT` segment without its lengths, and any other segment as it is. -/
def TileSegment.dropPlt : TileSegment → TileSegment
  | .plt p => .plt { p with lengths := #[] }
  | s => s

/-- Packet lengths that a list of segments stores. -/
def segsPlt (xs : Array TileSegment) : Nat := (xs.toList.map TileSegment.pltCount).sum

/-- Packet lengths that the header of a tile-part stores. -/
def TilePartHeader.pltCount (p : TilePartHeader) : Nat := segsPlt p.segments

/-- Packet lengths that some tile-parts store. -/
def partsPlt (ps : Array TilePartHeader) : Nat := (ps.toList.map TilePartHeader.pltCount).sum

/-- Packet lengths that the tile-parts of all tiles store. -/
def gridPlt (parts : Array (Array TilePartHeader)) : Nat := (parts.toList.map partsPlt).sum

/-- The segments without packet lengths if `over`. -/
def trimSegs (over : Bool) (xs : Array TileSegment) : Array TileSegment :=
  if over then xs.map TileSegment.dropPlt else xs

/-- The tile-part without packet lengths if `over`. -/
def TilePartHeader.trim (over : Bool) (p : TilePartHeader) : TilePartHeader :=
  { p with segments := trimSegs over p.segments }

/-- The tile without packet lengths, in its tile-parts and in the merged list, if `over`. -/
def Tile.trim (over : Bool) (t : Tile) : Tile :=
  { t with parts := t.parts.map (·.trim over), plt := if over then #[] else t.plt }

/-- The tile-parts of all tiles without packet lengths if `over`. -/
def trimGrid (over : Bool) (parts : Array (Array TilePartHeader)) : Array (Array TilePartHeader) :=
  if over then parts.map (·.map (·.trim true)) else parts

/-! ## The bounded parser -/

/-- `addTileSegment` with the number `n` of lengths read so far. If the lengths of a `PLT` segment
pass `max`, those of the segments before it are dropped too. -/
def addTileSegmentCap (L : Limits) (csiz : Nat) (first ppm : Bool) (acc : TPAcc) (n : Nat) (m : UInt16)
    (body : Reader) : Except Error (TPAcc × Nat) :=
  if m == Code.PLT then
    match parsePLT body with
    | .error e => .error e
    | .ok p =>
      let total := n + p.lengths.size
      if total ≤ L.maxPackets then
        .ok ({ acc with segments := acc.segments.push (.plt p) }, total)
      else
        let segments := if n ≤ L.maxPackets then acc.segments.map TileSegment.dropPlt else acc.segments
        .ok ({ acc with segments := segments.push (.plt { p with lengths := #[] }) }, total)
  else
    match addTileSegment L csiz first ppm acc m body with
    | .error e => .error e
    | .ok acc => .ok (acc, n)

/-- `headerLoop` with a bounded number of stored packet lengths; `n` were read so far. -/
def headerLoopCap (L : Limits) (csiz : Nat) (first ppm : Bool) :
    Nat → TPAcc → Nat → Reader → Except Error ((TPAcc × Nat) × Reader)
  | 0, _, _, r => .error (r.truncErr "tile-part header: no SOD")
  | fuel + 1, acc, n, r =>
    match r.u16be with
    | .error _ => .error (r.truncErr "tile-part header: no SOD")
    | .ok (m, r1) =>
      if L.maxMarkerSegments ≤ acc.before + acc.markers.size then
        .error (markerLimit L r (acc.before + acc.markers.size))
      else if m == Code.SOD then
        .ok (({ acc with markers := acc.markers.push { code := m, pos := r.pos, len := 2 } }, n), r1)
      else if m < 0xFF01 then .error (malformedAt r s!"expected a marker, found {hex m.toNat}")
      else if 0xFF30 ≤ m ∧ m ≤ 0xFF3F then
        headerLoopCap L csiz first ppm fuel
          { acc with markers := acc.markers.push { code := m, pos := r.pos, len := 2 } } n r1
      else if forbiddenInTile m then
        .error (malformedAt r s!"marker {hex m.toNat} not allowed in a tile-part header")
      else
        match readSegment r1 with
        | .error e => .error e
        | .ok (body, len, r2) =>
          let acc := { acc with markers := acc.markers.push { code := m, pos := r.pos,
                                                               len := len + 2 } }
          match addTileSegmentCap L csiz first ppm acc n m body with
          | .error e => .error e
          | .ok (acc, n) => headerLoopCap L csiz first ppm fuel acc n r2

/-- The state of the bounded tile-part loop. -/
structure CapState where
  /-- The state of `tilePartLoop`, without packet lengths once `total` passes `maxPackets`. -/
  st : State
  /-- The number of packet lengths read for each tile. -/
  counts : Array Nat
  /-- The number of packet lengths read. -/
  total : Nat

/-- What one tile-part adds to the state. -/
structure CapPart where
  /-- The tile index. -/
  tile : Nat
  /-- The tile-part. -/
  part : TilePartHeader
  /-- POC entries read so far. -/
  pocEntries : Nat
  /-- Markers of the headers read so far. -/
  markers : Nat
  /-- The first completion so far. -/
  firstDone : Option (Nat × Nat)
  /-- The number of packet lengths read so far. -/
  total : Nat

/-- The state with one more tile-part. The first time the count passes `max`, the lengths of all
earlier tile-parts are dropped. -/
@[inline] def addPartCap (max : Nat) (s : CapState) (x : CapPart) : CapState :=
  match s, x with
  | ⟨⟨parts, count, _, _, _⟩, counts, total⟩, ⟨i, part, pocEntries, markers, firstDone, now⟩ =>
    let parts := if total ≤ max ∧ max < now then trimGrid true parts else parts
    ⟨⟨parts.modify i (·.push part), count + 1, pocEntries, markers, firstDone⟩,
      counts.modify i (· + (now - total)), now⟩

/-- `readTilePart` with a bounded number of stored packet lengths, and without the change of state. -/
def readPartCap (c : Ctx) (s : CapState) (r : Reader) : Except Error (CapPart × Reader) := do
  let start := r.pos
  let (_, r1) ← r.u16be
  let (body, len, r2) ← readSegment r1
  let sot ← parseSOT body
  let i := sot.isot.toNat
  let loc : Location := .atOffset r.stage start
  require r (i < c.numTiles) s!"Isot = {i} ≥ number of tiles {c.numTiles}"
  c.limits.check loc .tileParts (s.st.total + 1)
  let prev := s.st.parts[i]?.getD #[]
  c.limits.check loc .tilePartsPerTile (prev.size + 1)
  c.limits.check loc .tilePartsPerTile sot.tnsot.toNat
  require r (sot.tpsot.toNat = prev.size)
    s!"tile {i}: TPsot = {sot.tpsot}, expected {prev.size} (tile-parts in TPsot order)"
  require r (prev.all fun p => p.sot.tnsot = 0 ∨ sot.tnsot = 0 ∨ p.sot.tnsot = sot.tnsot)
    s!"tile {i}: inconsistent TNsot {sot.tnsot}"
  let stop ← if sot.psot = 0 then
      if endsWithEOC r then pure (r.stop - 2)
      else throw (r.truncErr "Psot = 0 but the codestream does not end with EOC")
    else
      let e := start + sot.psot.toNat
      if e ≤ r.stop then pure e
      else throw (r.truncErr s!"tile-part of Psot = {sot.psot} extends past the end of data")
  let (tp, rNext) ← r2.take (stop - r2.pos)
  let acc : TPAcc := { markers := #[{ code := Code.SOT, pos := start, len := len + 2 }],
                       pocEntries := s.st.pocEntries, before := s.st.markers }
  let ((acc, total), rData) ←
    headerLoopCap c.limits c.csiz (sot.tpsot = 0) c.ppm tp.remaining acc s.total tp
  let part : TilePartHeader :=
    { sot, pos := start, segments := acc.segments, markers := acc.markers,
      data := { offset := rData.pos, length := rData.remaining } }
  let tn := if sot.tnsot ≠ 0 then sot.tnsot.toNat
    else prev.foldl (fun a p => if p.sot.tnsot ≠ 0 then p.sot.tnsot.toNat else a) 0
  let firstDone := match s.st.firstDone with
    | some d => some d
    | none => if tn ≠ 0 ∧ sot.tpsot.toNat + 1 = tn then some (i, tn) else none
  return (⟨i, part, acc.pocEntries, s.st.markers + acc.markers.size, firstDone, total⟩, rNext)

/-- `tilePartLoop` with a bounded number of stored packet lengths. -/
def tilePartLoopCap (c : Ctx) : Nat → CapState → Reader → Except Error CapState
  | 0, _, r => .error (r.truncErr "codestream: fuel exhausted before EOC")
  | fuel + 1, s, r =>
    match r.u16be with
    | .error _ => .error (r.truncErr "codestream ends without EOC")
    | .ok (m, _) =>
      if m == Code.EOC then .ok s
      else if m != Code.SOT then
        .error (malformedAt r s!"expected SOT or EOC, found {hex m.toNat}")
      else
        match readPartCap c s r with
        | .error e => .error e
        | .ok (x, r') => tilePartLoopCap c fuel (addPartCap c.limits.maxPackets s x) r'

/-- `assembleTiles` with the number of packet lengths of each tile given in `counts`. -/
def assembleTilesCap (L : Limits) (corr : Bool) (parts : Array (Array TilePartHeader))
    (counts : Array Nat) : Nat → Nat → Nat → Array Tile → Except Error (Array Tile)
  | 0, _, _, acc => .ok acc
  | n + 1, i, packets, acc =>
    let ps := parts[i]?.getD #[]
    if ps.isEmpty then assembleTilesCap L corr parts counts n (i + 1) packets acc
    else
      match assembleTile corr i ps with
      | .error e => .error e
      | .ok t =>
        let packets := packets + counts[i]?.getD 0
        match L.check (.atOffset .marker ((ps[0]?.map (·.pos)).getD 0)) .packets packets with
        | .error e => .error e
        | .ok () => assembleTilesCap L corr parts counts n (i + 1) packets (acc.push t)

/-- The bounded state before the first tile-part of `n` tiles. -/
def CapState.start (n pocEntries markers : Nat) : CapState :=
  ⟨{ parts := Array.replicate n #[], total := 0, pocEntries, markers }, Array.replicate n 0, 0⟩

/-- `parseTileParts` with at most `maxPackets` stored packet lengths, besides those of the segment
that is being read. -/
def parseTilePartsFast (L : Limits) (mh : MainHeader) (r : Reader) : Except Error (Array Tile) := do
  let n := numTiles mh.siz
  L.check (.atOffset r.stage r.pos) .tiles n
  let c : Ctx := { limits := L, csiz := mh.siz.csiz, numTiles := n,
                   ppm := mh.pointers.any (·.code == Code.PPM) }
  let s ← tilePartLoopCap c r.remaining
    (.start n (mh.poc.foldl (fun a p => a + p.entries.size) 0) mh.markers.size) r
  assembleTilesCap L (tnsotCorrection s.st.parts s.st.firstDone) s.st.parts s.counts n 0 0 #[]

/-! ## The bounded parser reads the same -/

/-- What the bounded header loop holds in place of `a`, with `base` lengths in earlier headers. -/
def capAcc (max base : Nat) (a : TPAcc) : TPAcc × Nat :=
  ({ a with segments := trimSegs (max < base + segsPlt a.segments) a.segments },
    base + segsPlt a.segments)

/-- What the bounded tile-part loop holds in place of `st`. -/
def capState (max : Nat) (st : State) : CapState :=
  ⟨{ st with parts := trimGrid (max < gridPlt st.parts) st.parts }, st.parts.map partsPlt,
    gridPlt st.parts⟩

private theorem segsPlt_push (xs : Array TileSegment) (s : TileSegment) :
    segsPlt (xs.push s) = segsPlt xs + s.pltCount := by simp [segsPlt]

private theorem dropPlt_idem (s : TileSegment) : s.dropPlt.dropPlt = s.dropPlt := by cases s <;> rfl

private theorem trimSegs_push (o : Bool) (xs : Array TileSegment) (s : TileSegment)
    (h : s.dropPlt = s) : trimSegs o (xs.push s) = (trimSegs o xs).push s := by
  cases o <;> simp [trimSegs, h]

private theorem map_bind {α β γ : Type} (x : Except Error α) (f : α → Except Error β) (g : β → γ) :
    (x >>= f).map g = x >>= fun a => (f a).map g := by cases x <;> rfl

private theorem map_ite {α β : Type} (g : α → β) (p : Prop) [Decidable p] (x y : Except Error α) :
    (if p then x else y).map g = if p then x.map g else y.map g := by split <;> rfl

private theorem bind_ok {α β : Type} {x : Except Error α} {f : α → Except Error β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem capAcc_push (max base : Nat) (a : TPAcc) (s : TileSegment) (cod qcd : Bool) (e : Nat)
    (h0 : s.pltCount = 0) (h : s.dropPlt = s) :
    (capAcc max base { a with segments := a.segments.push s, cod, qcd, pocEntries := e }).1 =
      { (capAcc max base a).1 with
        segments := (capAcc max base a).1.segments.push s, cod, qcd, pocEntries := e } := by
  simp only [capAcc, segsPlt_push, h0, Nat.add_zero, trimSegs_push _ _ _ h]

private theorem add_count {L : Limits} {csiz : Nat} {first ppm : Bool} {a z : TPAcc} {m : UInt16}
    {body : Reader} (hm : (m == Code.PLT) = false)
    (ok : addTileSegment L csiz first ppm a m body = .ok z) :
    segsPlt z.segments = segsPlt a.segments := by
  unfold addTileSegment at ok
  simp only [hm] at ok
  generalize (firstPartOnly m && !first) = b0 at ok
  generalize (m == Code.COD) = b1 at ok
  generalize (m == Code.COC) = b2 at ok
  generalize (m == Code.QCD) = b3 at ok
  generalize (m == Code.QCC) = b4 at ok
  generalize (m == Code.RGN) = b5 at ok
  generalize (m == Code.POC) = b6 at ok
  generalize (m == Code.PPT) = b7 at ok
  generalize (m == Code.COM) = b8 at ok
  cases b0; case true => cases ok
  cases b1
  case true =>
    obtain ⟨_, _, ok⟩ := bind_ok ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok; simp only [segsPlt_push, TileSegment.pltCount, Nat.add_zero]
  cases b2
  case true =>
    obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok; simp only [segsPlt_push, TileSegment.pltCount, Nat.add_zero]
  cases b3
  case true =>
    obtain ⟨_, _, ok⟩ := bind_ok ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok; simp only [segsPlt_push, TileSegment.pltCount, Nat.add_zero]
  cases b4
  case true =>
    obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok; simp only [segsPlt_push, TileSegment.pltCount, Nat.add_zero]
  cases b5
  case true =>
    obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok; simp only [segsPlt_push, TileSegment.pltCount, Nat.add_zero]
  cases b6
  case true =>
    obtain ⟨_, _, ok⟩ := bind_ok ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok; simp only [segsPlt_push, TileSegment.pltCount, Nat.add_zero]
  cases b7
  case true =>
    obtain ⟨_, _, ok⟩ := bind_ok ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok; simp only [segsPlt_push, TileSegment.pltCount, Nat.add_zero]
  cases b8
  case true =>
    obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok; simp only [segsPlt_push, TileSegment.pltCount, Nat.add_zero]
  cases ok; simp only [segsPlt_push, TileSegment.pltCount, Nat.add_zero]

/-- Segments other than `PLT` are added to the bounded list as to the full one. -/
private theorem add_other {L : Limits} {csiz : Nat} {first ppm : Bool} {a : TPAcc} {m : UInt16}
    {body : Reader} (hm : (m == Code.PLT) = false) (max base : Nat) :
    addTileSegment L csiz first ppm (capAcc max base a).1 m body =
      (addTileSegment L csiz first ppm a m body).map fun z => (capAcc max base z).1 := by
  have push (s : TileSegment) (h0 : s.pltCount = 0) (h : s.dropPlt = s) (cod qcd : Bool) (e : Nat) :
      (pure { (capAcc max base a).1 with
        segments := (capAcc max base a).1.segments.push s, cod, qcd, pocEntries := e } :
          Except Error TPAcc) =
        (pure { a with segments := a.segments.push s, cod, qcd, pocEntries := e } :
          Except Error TPAcc).map fun z => (capAcc max base z).1 :=
    congrArg Except.ok (capAcc_push max base a s cod qcd e h0 h).symm
  unfold addTileSegment
  simp only [hm]
  generalize (firstPartOnly m && !first) = b0
  generalize (m == Code.COD) = b1
  generalize (m == Code.COC) = b2
  generalize (m == Code.QCD) = b3
  generalize (m == Code.QCC) = b4
  generalize (m == Code.RGN) = b5
  generalize (m == Code.POC) = b6
  generalize (m == Code.PPT) = b7
  generalize (m == Code.COM) = b8
  cases b0; case true => rfl
  cases b1
  case true =>
    exact (bind_congr fun _ => (bind_congr fun _ => push _ rfl rfl ..).trans (map_bind ..).symm).trans
      (map_bind ..).symm
  cases b2
  case true =>
    exact (bind_congr fun _ => push _ rfl rfl ..).trans (map_bind ..).symm
  cases b3
  case true =>
    exact (bind_congr fun _ => (bind_congr fun _ => push _ rfl rfl ..).trans (map_bind ..).symm).trans
      (map_bind ..).symm
  cases b4
  case true =>
    exact (bind_congr fun _ => push _ rfl rfl ..).trans (map_bind ..).symm
  cases b5
  case true =>
    exact (bind_congr fun _ => push _ rfl rfl ..).trans (map_bind ..).symm
  cases b6
  case true =>
    exact (bind_congr fun _ => (bind_congr fun _ => push _ rfl rfl ..).trans (map_bind ..).symm).trans
      (map_bind ..).symm
  cases b7
  case true =>
    exact (bind_congr fun _ => (bind_congr fun _ => push _ rfl rfl ..).trans (map_bind ..).symm).trans
      (map_bind ..).symm
  cases b8
  case true =>
    exact (bind_congr fun _ => push _ rfl rfl ..).trans (map_bind ..).symm
  exact push _ rfl rfl ..

/-- One header segment. -/
private theorem add_cap (L : Limits) (csiz : Nat) (first ppm : Bool) (base : Nat) (a : TPAcc)
    (m : UInt16) (body : Reader) :
    addTileSegmentCap L csiz first ppm (capAcc L.maxPackets base a).1 (capAcc L.maxPackets base a).2 m
        body = (addTileSegment L csiz first ppm a m body).map (capAcc L.maxPackets base) := by
  unfold addTileSegmentCap
  cases hm : m == Code.PLT with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, add_other hm]
    cases h : addTileSegment L csiz first ppm a m body with
    | error => rfl
    | ok z =>
      simp only [Except.map, capAcc, add_count hm h]
  | true =>
    have e : m = Code.PLT := eq_of_beq hm
    subst e
    have ref : addTileSegment L csiz first ppm a Code.PLT body =
        (parsePLT body).map fun p => { a with segments := a.segments.push (.plt p) } := by
      cases h : parsePLT body <;> simp [addTileSegment, firstPartOnly, h] <;> rfl
    rw [ref]
    cases parsePLT body with
    | error => rfl
    | ok p =>
      simp only [↓reduceIte, Except.map, capAcc, segsPlt_push, TileSegment.pltCount, Nat.add_assoc]
      by_cases h1 : base + (segsPlt a.segments + p.lengths.size) ≤ L.maxPackets
      · have h2 : ¬ L.maxPackets < base + (segsPlt a.segments + p.lengths.size) := by omega
        have h3 : ¬ L.maxPackets < base + segsPlt a.segments := by omega
        simp only [h1, h2, h3, ↓reduceIte, decide_false, trimSegs, Bool.false_eq_true]
      · have h2 : L.maxPackets < base + (segsPlt a.segments + p.lengths.size) := by omega
        by_cases h3 : base + segsPlt a.segments ≤ L.maxPackets
        · have h4 : ¬ L.maxPackets < base + segsPlt a.segments := by omega
          simp [h1, h2, h3, h4, trimSegs, TileSegment.dropPlt]
        · have h4 : L.maxPackets < base + segsPlt a.segments := by omega
          simp [h1, h2, h3, h4, trimSegs, TileSegment.dropPlt]

/-- The header loop. -/
theorem headerLoopCap_eq (L : Limits) (csiz : Nat) (first ppm : Bool) (base : Nat) :
    ∀ (fuel : Nat) (a : TPAcc) (r : Reader),
      headerLoopCap L csiz first ppm fuel (capAcc L.maxPackets base a).1 (capAcc L.maxPackets base a).2 r =
        (headerLoop L csiz first ppm fuel a r).map fun z => (capAcc L.maxPackets base z.1, z.2)
  | 0, _, _ => rfl
  | fuel + 1, a, r => by
    unfold headerLoopCap headerLoop
    cases r.u16be with
    | error => rfl
    | ok q =>
      obtain ⟨m, r1⟩ := q
      dsimp only
      change (if L.maxMarkerSegments ≤ a.before + a.markers.size then _ else _) = _
      split
      · rfl
      split
      · rfl
      split
      · rfl
      split
      · exact headerLoopCap_eq L csiz first ppm base fuel 
          { a with markers := a.markers.push { code := m, pos := r.pos, len := 2 } } r1
      split
      · rfl
      cases readSegment r1 with
      | error => rfl
      | ok q =>
        obtain ⟨body, len, r2⟩ := q
        dsimp only
        rw [show addTileSegmentCap L csiz first ppm
          { (capAcc L.maxPackets base a).1 with
            markers := (capAcc L.maxPackets base a).1.markers.push
              { code := m, pos := r.pos, len := len + 2 } }
            (capAcc L.maxPackets base a).2 m body = _ from add_cap L csiz first ppm base
          { a with markers := a.markers.push { code := m, pos := r.pos, len := len + 2 } } m body]
        cases addTileSegment L csiz first ppm
          { a with markers := a.markers.push { code := m, pos := r.pos, len := len + 2 } } m body with
        | error => rfl
        | ok z => exact headerLoopCap_eq L csiz first ppm base fuel z r2

/-- The header loop on a header without segments, `base` lengths being read before. -/
theorem headerLoopCap_start (L : Limits) (csiz : Nat) (first ppm : Bool) (fuel base : Nat)
    (a : TPAcc) (h : a.segments = #[]) (r : Reader) :
    headerLoopCap L csiz first ppm fuel a base r =
      (headerLoop L csiz first ppm fuel a r).map fun z => (capAcc L.maxPackets base z.1, z.2) := by
  rw [← headerLoopCap_eq]
  obtain ⟨segs, _⟩ := a
  cases h
  simp [capAcc, segsPlt, trimSegs]

private theorem bind_congr_ok {α β : Type} {x : Except Error α} {f g : α → Except Error β}
    (h : ∀ a, x = .ok a → f a = g a) : (x >>= f) = (x >>= g) := by
  cases x with
  | error => rfl
  | ok a => exact h a rfl

/-- The row of a tile in the bounded state. -/
theorem trimGrid_get (o : Bool) (parts : Array (Array TilePartHeader)) (i : Nat) :
    (trimGrid o parts)[i]?.getD #[] = (parts[i]?.getD #[]).map (·.trim o) := by
  cases o
  · have : (fun p : TilePartHeader => p.trim false) = id := rfl
    simp [trimGrid, this]
  · cases h : parts[i]? <;> simp [trimGrid, h]

private theorem sum_modify (p : TilePartHeader) : ∀ (xs : List (Array TilePartHeader)) (i : Nat),
    i < xs.length → ((xs.modify i (·.push p)).map partsPlt).sum = (xs.map partsPlt).sum + p.pltCount
  | [], _, h => by cases h
  | x :: xs, 0, _ => by simp [partsPlt]; omega
  | x :: xs, i + 1, h => by
    have := sum_modify p xs i (by simpa using h)
    simp only [List.modify_succ_cons, List.map_cons, List.sum_cons]; omega

/-- One more tile-part adds its packet lengths. -/
theorem gridPlt_push {parts : Array (Array TilePartHeader)} {i : Nat} (p : TilePartHeader)
    (h : i < parts.size) : gridPlt (parts.modify i (·.push p)) = gridPlt parts + p.pltCount := by
  unfold gridPlt
  rw [Array.toList_modify]
  exact sum_modify p _ i (by simpa using h)

private theorem trim_trim (p : TilePartHeader) : (p.trim true).trim true = p.trim true := by
  simp [TilePartHeader.trim, trimSegs, Function.comp_def, dropPlt_idem]

private theorem trimGrid_true (o : Bool) (parts : Array (Array TilePartHeader)) :
    trimGrid true (trimGrid o parts) = trimGrid true parts := by
  cases o
  · rfl
  · simp [trimGrid, Function.comp_def, trim_trim]

private theorem trimGrid_push (o : Bool) (parts : Array (Array TilePartHeader)) (i : Nat)
    (p : TilePartHeader) :
    (trimGrid o parts).modify i (·.push (p.trim o)) = trimGrid o (parts.modify i (·.push p)) := by
  cases o
  · rfl
  · apply Array.ext
    · simp [trimGrid]
    · intro j h1 h2
      simp only [trimGrid, ↓reduceIte, Array.getElem_modify, Array.getElem_map]
      split <;> simp

/-- Adding a tile-part to the bounded state. -/
theorem addPartCap_eq (max : Nat) (st : State) (i : Nat) (p : TilePartHeader) (e m : Nat)
    (d : Option (Nat × Nat)) (h : i < st.parts.size) :
    addPartCap max (capState max st)
        ⟨i, p.trim (max < gridPlt st.parts + p.pltCount), e, m, d, gridPlt st.parts + p.pltCount⟩ =
      capState max { parts := st.parts.modify i (·.push p), total := st.total + 1, pocEntries := e,
                     markers := m, firstDone := d } := by
  have counts : (st.parts.map partsPlt).modify i (· + (gridPlt st.parts + p.pltCount - gridPlt st.parts)) =
      (st.parts.modify i (·.push p)).map partsPlt := by
    apply Array.ext
    · simp
    · intro j h1 h2
      simp only [Array.getElem_modify, Array.getElem_map]
      split
      · simp only [partsPlt, Array.toList_push, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
        omega
      · rfl
  unfold addPartCap capState
  dsimp only
  rw [counts, gridPlt_push p h]
  congr 2
  rw [← trimGrid_push]
  by_cases h1 : gridPlt st.parts ≤ max ∧ max < gridPlt st.parts + p.pltCount
  · simp only [h1, and_self, ↓reduceIte, trimGrid_true, decide_true]
  · rw [ite_eq_right h1]
    congr 2
    exact decide_eq_decide.2 (by omega)

private theorem all_parts (xs : Array TilePartHeader) (f : TilePartHeader → TilePartHeader)
    (p : TilePartHeader → Bool) : (xs.map f).all p = xs.all fun a => p (f a) := by simp

/-- A fold over changed tile-parts. -/
theorem foldl_parts {β : Type} (xs : Array TilePartHeader) (f : TilePartHeader → TilePartHeader)
    (g : β → TilePartHeader → β) (b : β) :
    (xs.map f).foldl g b = xs.foldl (fun b a => g b (f a)) b := by
  rw [← Array.foldl_toList, ← Array.foldl_toList]; simp [List.foldl_map]

/-- One tile-part: the bounded parser accepts it, or gives the same error. -/
theorem readPartCap_eq (c : Ctx) (st : State) (size : st.parts.size = c.numTiles) (r : Reader) :
    ((readPartCap c (capState c.limits.maxPackets st) r).map fun x =>
        (addPartCap c.limits.maxPackets (capState c.limits.maxPackets st) x.1, x.2)) =
      (readTilePart c st r).map fun x => (capState c.limits.maxPackets x.1, x.2) := by
  unfold readPartCap readTilePart
  simp only [map_bind, map_ite]
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun sot => ?_
  refine bind_congr_ok fun _ room => ?_
  have inside : sot.isot.toNat < st.parts.size := by
    rw [size]
    unfold require at room
    split at room
    · exact of_decide_eq_true (by assumption)
    · cases room
  have prev : ((capState c.limits.maxPackets st).st.parts)[sot.isot.toNat]?.getD #[] =
      (st.parts[sot.isot.toNat]?.getD #[]).map (·.trim (c.limits.maxPackets < gridPlt st.parts)) :=
    trimGrid_get ..
  simp only [prev, all_parts, foldl_parts]
  simp only [Array.size_map]
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ =>
    bind_congr fun _ => ?_
  obtain ⟨parts, total, entries, markers, done⟩ := st
  have loop (first : Bool) (k : Nat) (x : MarkerPos) (tp : Reader) :=
    headerLoopCap_start c.limits c.csiz first c.ppm k (gridPlt parts)
      { markers := #[x], pocEntries := entries, before := markers } rfl tp
  split <;> split <;> try rfl
  all_goals
    simp only [pure_bind]
    refine bind_congr fun tp => ?_
    refine (congrArg (· >>= _) (loop ..)).trans ?_
    cases headerLoop c.limits c.csiz (sot.tpsot = 0) c.ppm tp.1.remaining _ tp.1 with
    | error => rfl
    | ok z =>
      refine Eq.trans ?_ (congrArg (fun s => Except.ok (s, tp.2)) (addPartCap_eq c.limits.maxPackets ⟨parts, total, entries, markers, done⟩ sot.isot.toNat
        { sot, pos := r.pos, segments := z.1.segments, markers := z.1.markers,
          data := { offset := z.2.pos, length := z.2.remaining } } z.1.pocEntries _ _ inside))
      cases done <;> rfl

/-- A successful step keeps the number of tiles. -/
theorem read_size {c : Ctx} {st z : State} {r t : Reader}
    (ok : readTilePart c st r = .ok (z, t)) : z.parts.size = st.parts.size := by
  unfold readTilePart at ok
  iterate 9 obtain ⟨_, _, ok⟩ := bind_ok ok
  dsimp only at ok
  split at ok <;> split at ok <;> try contradiction
  all_goals
    simp only [pure_bind] at ok
    iterate 2 obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok
    simp

/-- The tile-part loop. -/
theorem tilePartLoopCap_eq (c : Ctx) : ∀ (fuel : Nat) (st : State) (r : Reader),
    st.parts.size = c.numTiles →
    tilePartLoopCap c fuel (capState c.limits.maxPackets st) r =
      (tilePartLoop c fuel st r).map (capState c.limits.maxPackets)
  | 0, _, _, _ => rfl
  | fuel + 1, st, r, size => by
    have step := readPartCap_eq c st size r
    unfold tilePartLoopCap tilePartLoop
    cases r.u16be with
    | error => rfl
    | ok q =>
      dsimp only
      split
      · rfl
      split
      · rfl
      cases ref : readTilePart c st r with
      | error =>
        rw [ref] at step
        cases fast : readPartCap c (capState c.limits.maxPackets st) r with
        | error => rw [fast] at step; cases step; rfl
        | ok => rw [fast] at step; cases step
      | ok z =>
        rw [ref] at step
        cases fast : readPartCap c (capState c.limits.maxPackets st) r with
        | error => rw [fast] at step; cases step
        | ok x =>
          rw [fast] at step
          simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at step
          dsimp only
          rw [step.1, step.2]
          exact tilePartLoopCap_eq c fuel z.1 z.2 ((read_size ref).trans size)

/-! ### Tiles -/

/-- The `PLT` segment in a header segment. -/
private def pltOf : TileSegment → Option PLT
  | .plt x => some x
  | _ => none

private theorem partPlt_def (p : TilePartHeader) : partPlt p =
    (sortUnique PLT.zplt (.atOffset .marker p.pos) "Zplt" (p.segments.filterMap pltOf) >>= fun xs =>
      .ok (xs.foldl (fun acc x => acc ++ x.lengths) #[])) := by
  unfold partPlt
  have : (fun | .plt x => some x | _ => none : TileSegment → Option PLT) = pltOf := by
    funext s; cases s <;> rfl
  exact congrArg (fun f => sortUnique PLT.zplt (.atOffset .marker p.pos) "Zplt"
    (p.segments.filterMap f) >>= _) this

/-- Dropping the lengths does not change what is selected from the other segments. -/
theorem select_trim {α : Type} (o : Bool) (xs : Array TileSegment) (f : TileSegment → Option α)
    (h : ∀ s, f s.dropPlt = f s) : (trimSegs o xs).filterMap f = xs.filterMap f := by
  cases o
  · rfl
  · simp only [trimSegs, ↓reduceIte, Array.filterMap_map]
    congr 1; funext s; exact h s

private theorem plts_trim (xs : Array TileSegment) :
    (trimSegs true xs).filterMap pltOf =
      (xs.filterMap pltOf).map fun x => { x with lengths := #[] } := by
  simp only [trimSegs, ↓reduceIte, Array.filterMap_map, Array.map_filterMap]
  congr 1; funext s; cases s <;> rfl

/-- The error of `sortUnique` depends on the keys only. -/
private theorem sortUnique_map {α : Type} (key : α → UInt8) (f : α → α) (h : ∀ x, key (f x) = key x)
    (loc : Location) (what : String) (xs : Array α) :
    (sortUnique key loc what (xs.map f)).map (fun _ => ()) =
      (sortUnique key loc what xs).map fun _ => () := by
  have keys : ByteKeySort.countedKeys key (xs.map f) = ByteKeySort.countedKeys key xs := by
    unfold ByteKeySort.countedKeys ByteKeySort.keyCounts
    simp only [← Array.foldl_toList, Array.toList_map, List.foldl_map, h]
  unfold sortUnique
  dsimp only
  simp only [ByteKeySort.sorted_keys, keys]
  cases firstDup (ByteKeySort.countedKeys key xs) <;> rfl

private theorem sortUnique_perm {α : Type} {key : α → UInt8} {loc : Location} {what : String}
    {xs ys : Array α} (ok : sortUnique key loc what xs = .ok ys) : ys.Perm xs := by
  unfold sortUnique at ok
  dsimp only at ok
  split at ok
  · cases ok
  · cases ok; exact ByteKeySort.sorted_perm key xs

private theorem sum_segs : ∀ xs : List TileSegment,
    ((xs.filterMap pltOf).map fun x : PLT => x.lengths.size).sum =
      (xs.map TileSegment.pltCount).sum
  | [] => rfl
  | x :: xs => by
    have := sum_segs xs
    cases x <;> simp only [List.filterMap_cons, pltOf, List.map_cons, List.sum_cons,
      TileSegment.pltCount, this, Nat.zero_add]

private theorem concat_size : ∀ (xs : List PLT) (a : Array Nat),
    (xs.foldl (fun acc x => acc ++ x.lengths) a).size = a.size + (xs.map (·.lengths.size)).sum
  | [], _ => rfl
  | x :: xs, a => by
    rw [List.foldl_cons, concat_size xs, Array.size_append, List.map_cons, List.sum_cons, Nat.add_assoc]

private theorem partPlt_size {p : TilePartHeader} {xs : Array Nat} (ok : partPlt p = .ok xs) :
    xs.size = p.pltCount := by
  rw [partPlt_def] at ok
  obtain ⟨ys, sorted, ok⟩ := bind_ok ok
  cases ok
  have perm := (sortUnique_perm sorted).toList.map (fun x : PLT => x.lengths.size)
  rw [← Array.foldl_toList, concat_size, perm.sum_nat, Array.toList_filterMap, sum_segs]
  simp [TilePartHeader.pltCount, segsPlt]

/-- `partPlt` on a tile-part without lengths: the same error, or no lengths. -/
private theorem partPlt_trim (p : TilePartHeader) :
    partPlt (p.trim true) = (partPlt p).map fun _ => #[] := by
  have err := sortUnique_map PLT.zplt (fun x => { x with lengths := #[] }) (fun _ => rfl)
    (.atOffset .marker p.pos) "Zplt" (p.segments.filterMap pltOf)
  rw [partPlt_def, partPlt_def]
  dsimp only [TilePartHeader.trim]
  rw [plts_trim]
  cases fast : sortUnique PLT.zplt (.atOffset .marker p.pos) "Zplt"
      ((p.segments.filterMap pltOf).map
        fun x : PLT => { x with lengths := #[] }) with
  | error e =>
    rw [fast] at err
    cases ref : sortUnique PLT.zplt (.atOffset .marker p.pos) "Zplt"
        (p.segments.filterMap pltOf) with
    | error e' => rw [ref] at err; cases err; rfl
    | ok => rw [ref] at err; cases err
  | ok ys =>
    rw [fast] at err
    cases ref : sortUnique PLT.zplt (.atOffset .marker p.pos) "Zplt"
        (p.segments.filterMap pltOf) with
    | error => rw [ref] at err; cases err
    | ok =>
      have none : ∀ y ∈ ys.toList, y.lengths.size = 0 := by
        intro y hy
        have := (sortUnique_perm fast).mem_iff.1 (Array.mem_toList_iff.1 hy)
        obtain ⟨_, _, rfl⟩ := Array.mem_map.1 this
        rfl
      refine congrArg Except.ok (Array.eq_empty_of_size_eq_zero ?_)
      have zero : ∀ zs : List PLT, (∀ y ∈ zs, y.lengths.size = 0) → (zs.map (·.lengths.size)).sum = 0 := by
        intro zs
        induction zs with
        | nil => intro _; rfl
        | cons z zs ih =>
          intro h
          rw [List.map_cons, List.sum_cons, h z (by simp), ih fun y hy => h y (by simp [hy])]
      rw [← Array.foldl_toList, concat_size, zero _ none]
      rfl

private theorem parts_size : ∀ (ps : List TilePartHeader) (a xs : Array Nat),
    ps.foldlM (fun acc p => do return acc ++ (← partPlt p)) a = .ok xs →
      xs.size = a.size + (ps.map TilePartHeader.pltCount).sum
  | [], _, _, ok => by cases ok; rfl
  | p :: ps, a, xs, ok => by
    rw [List.foldlM_cons] at ok
    obtain ⟨b, h, ok⟩ := bind_ok ok
    obtain ⟨ys, part, h⟩ := bind_ok h
    cases h
    rw [parts_size ps _ _ ok, Array.size_append, partPlt_size part, List.map_cons, List.sum_cons,
      Nat.add_assoc]

private theorem parts_trim : ∀ (ps : List TilePartHeader) (a : Array Nat),
    (ps.map (·.trim true)).foldlM (fun acc p => do return acc ++ (← partPlt p)) #[] =
      (ps.foldlM (fun acc p => do return acc ++ (← partPlt p)) a).map fun _ => #[]
  | [], _ => rfl
  | p :: ps, a => by
    rw [List.map_cons, List.foldlM_cons, List.foldlM_cons, map_bind, partPlt_trim]
    cases h : partPlt p with
    | error => rfl
    | ok xs => exact parts_trim ps (a ++ xs)

/-- A tile assembled without packet lengths: the same error, or the same tile without them. -/
theorem assembleTile_trim (o corr : Bool) (i : Nat) (ps : Array TilePartHeader) :
    assembleTile corr i (ps.map (·.trim o)) = (assembleTile corr i ps).map (·.trim o) := by
  have first : ((ps.map (·.trim o))[0]?.map (·.pos)).getD 0 = (ps[0]?.map (·.pos)).getD 0 := by
    cases h : ps[0]? <;> simp [h, TilePartHeader.trim]
  have lengths : (ps.map (·.trim o)).foldlM (fun acc p => do return acc ++ (← partPlt p)) #[] =
      (ps.foldlM (fun acc p => do return acc ++ (← partPlt p)) #[]).map
        fun xs => if o then #[] else xs := by
    rw [← Array.foldlM_toList, ← Array.foldlM_toList]
    cases o with
    | false =>
      have : (fun p : TilePartHeader => p.trim false) = id := rfl
      simp only [this, Array.map_id, Bool.false_eq_true, ↓reduceIte]
      cases ps.toList.foldlM (fun acc p => do return acc ++ (← partPlt p)) (#[] : Array Nat) <;> rfl
    | true =>
      rw [Array.toList_map]
      exact parts_trim ps.toList #[]
  unfold assembleTile
  simp only [foldl_parts, first, lengths, map_ite, map_bind]
  have select (f : TileSegment → Option PPT) (h : ∀ s, f s.dropPlt = f s) :
      (fun (acc : Array PPT) (p : TilePartHeader) => acc ++ (p.trim o).segments.filterMap f) =
        fun acc p => acc ++ p.segments.filterMap f := by
    funext acc p; exact congrArg _ (select_trim o p.segments f h)
  rw [select]
  case h => intro s; cases s <;> rfl
  simp only [Array.size_map]
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  refine bind_congr fun _ => ?_
  cases Array.foldlM (fun acc p => do return acc ++ (← partPlt p)) #[] ps <;> rfl

/-- The merged list of a tile holds the lengths of its tile-parts. -/
theorem assembleTile_count {corr : Bool} {i : Nat} {ps : Array TilePartHeader} {t : Tile}
    (ok : assembleTile corr i ps = .ok t) : t.plt.size = partsPlt ps := by
  unfold assembleTile at ok
  dsimp only at ok
  split at ok <;> split at ok
  · cases ok
  case' isFalse.isTrue => cases ok
  all_goals
    obtain ⟨_, _, ok⟩ := bind_ok ok
    obtain ⟨xs, lengths, ok⟩ := bind_ok ok
    cases ok
    rw [← Array.foldlM_toList] at lengths
    simpa [partsPlt] using parts_size _ _ _ lengths

/-- The number of lengths of a tile in the bounded state. -/
theorem count_get (parts : Array (Array TilePartHeader)) (i : Nat) :
    (parts.map partsPlt)[i]?.getD 0 = partsPlt (parts[i]?.getD #[]) := by
  cases h : parts[i]? <;> simp [h, partsPlt]

/-- Assembling the bounded state: the same error, or the same tiles without lengths if `o`. -/
theorem assembleTilesCap_eq (L : Limits) (o corr : Bool) (parts : Array (Array TilePartHeader)) :
    ∀ (n i packets : Nat) (acc : Array Tile),
      assembleTilesCap L corr (trimGrid o parts) (parts.map partsPlt) n i packets (acc.map (·.trim o)) =
        (assembleTiles L corr parts n i packets acc).map fun ts => ts.map (·.trim o)
  | 0, _, _, _ => rfl
  | n + 1, i, packets, acc => by
    have first (ps : Array TilePartHeader) :
        ((ps.map (·.trim o))[0]?.map (·.pos)).getD 0 = (ps[0]?.map (·.pos)).getD 0 := by
      cases h : ps[0]? <;> simp [h, TilePartHeader.trim]
    have empty (ps : Array TilePartHeader) : (ps.map (·.trim o)).isEmpty = ps.isEmpty := by
      simp [Array.isEmpty]
    unfold assembleTilesCap assembleTiles
    simp only [trimGrid_get, count_get, empty, first, assembleTile_trim]
    split
    · exact assembleTilesCap_eq L o corr parts n (i + 1) packets acc
    cases h : assembleTile corr i (parts[i]?.getD #[]) with
    | error => rfl
    | ok t =>
      simp only [assembleTile_count h]
      dsimp only [Except.map]
      generalize L.check (.atOffset .marker _) .packets _ = k
      cases k with
      | error => rfl
      | ok =>
        dsimp only
        rw [← Array.map_push]
        exact assembleTilesCap_eq L o corr parts n (i + 1) _ (acc.push t)

/-- Nothing is dropped below the limit. -/
theorem trim_false (ts : Array Tile) : ts.map (·.trim false) = ts := by
  have : (fun t : Tile => t.trim false) = id := by
    funext t
    have h : t.parts.map (·.trim false) = t.parts := Array.map_id _
    simp only [Tile.trim, h, Bool.false_eq_true, ↓reduceIte, id_eq]
  rw [this, Array.map_id]

/-- The tiles that the strict parser returns hold at most `maxPackets` lengths. -/
theorem assembleTiles_within {L : Limits} {corr : Bool} {parts : Array (Array TilePartHeader)} :
    ∀ (n i packets : Nat) (acc : Array Tile) {out : Array Tile}, packets ≤ L.maxPackets →
      assembleTiles L corr parts n i packets acc = .ok out →
      packets + (((parts.toList.drop i).take n).map partsPlt).sum ≤ L.maxPackets
  | 0, _, _, _, _, h, _ => by simpa using h
  | n + 1, i, packets, acc, out, h, ok => by
    have row : (((parts.toList.drop i).take (n + 1)).map partsPlt).sum =
        partsPlt (parts[i]?.getD #[]) + (((parts.toList.drop (i + 1)).take n).map partsPlt).sum := by
      by_cases hi : i < parts.size
      · rw [List.drop_eq_getElem_cons (by simpa using hi)]
        simp [hi]
      · rw [List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by simp; omega)]
        simp [hi, partsPlt]
    rw [row]
    simp only [assembleTiles] at ok
    split at ok
    · rename_i empty
      have := assembleTiles_within n _ _ _ h ok
      rw [Array.isEmpty_iff.1 empty]
      simpa [partsPlt] using this
    cases ht : assembleTile corr i (parts[i]?.getD #[]) with
    | error => rw [ht] at ok; cases ok
    | ok t =>
      rw [ht] at ok
      dsimp only at ok
      split at ok
      · cases ok
      · rename_i room
        have := assembleTiles_within n _ _ _ ((Limits.check_eq_ok_iff ..).1 room) ok
        rw [assembleTile_count ht] at this
        omega

/-- The tile-part loop keeps the number of tiles. -/
theorem loop_size {c : Ctx} : ∀ (fuel : Nat) (st : State) (r : Reader) {z : State},
    tilePartLoop c fuel st r = .ok z → z.parts.size = st.parts.size
  | 0, _, _, _, ok => by cases ok
  | fuel + 1, st, r, z, ok => by
    simp only [tilePartLoop] at ok
    split at ok <;> try contradiction
    split at ok
    · cases ok; rfl
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i step
    exact (loop_size fuel _ _ ok).trans (read_size step)

/-- If the strict parser accepts the tiles, all lengths read are within the limit. -/
theorem assembleTiles_grid {L : Limits} {corr : Bool} {parts : Array (Array TilePartHeader)} {n : Nat}
    {out : Array Tile} (size : parts.size = n) (ok : assembleTiles L corr parts n 0 0 #[] = .ok out) :
    gridPlt parts ≤ L.maxPackets := by
  have := assembleTiles_within _ _ _ _ (Nat.zero_le _) ok
  rw [List.drop_zero, List.take_of_length_le (by simpa using Nat.le_of_eq size)] at this
  unfold gridPlt; omega

/-- The `TNsot` correction does not look at packet lengths. -/
theorem tnsotCorrection_trim (o : Bool) (parts : Array (Array TilePartHeader)) (d : Option (Nat × Nat)) :
    tnsotCorrection (trimGrid o parts) d = tnsotCorrection parts d := by
  cases o
  · rfl
  cases d with
  | none => rfl
  | some d =>
    unfold tnsotCorrection
    dsimp only
    congr 1
    cases h : parts[d.1]? with
    | none => simp [trimGrid, h]
    | some ps => cases h' : ps[d.2]? <;> simp [trimGrid, h, h', TilePartHeader.trim]

/-- The bounded state before the first tile-part. -/
theorem capState_start (max n e m : Nat) :
    capState max { parts := Array.replicate n #[], total := 0, pocEntries := e, markers := m } =
      .start n e m := by
  have zero : gridPlt (Array.replicate n #[]) = 0 := by simp [gridPlt, partsPlt]
  simp [capState, CapState.start, zero, trimGrid, partsPlt]

/-- **The compiled parser stores a bounded number of packet lengths.** It returns the same tiles, or
the same error with the same position and number, for every input. -/
@[csimp] theorem parseTileParts_eq_fast : @parseTileParts = @parseTilePartsFast := by
  funext L mh r
  unfold parseTileParts parseTilePartsFast
  refine bind_congr fun _ => ?_
  dsimp only
  rw [← capState_start L.maxPackets,
    show tilePartLoopCap _ r.remaining (capState L.maxPackets _) r = _ from tilePartLoopCap_eq _ _ _ _ (by simp)]
  cases loop : tilePartLoop _ r.remaining _ r with
  | error => rfl
  | ok st =>
    show assembleTiles L (tnsotCorrection st.parts st.firstDone) st.parts _ 0 0 #[] =
      assembleTilesCap L (tnsotCorrection (trimGrid _ st.parts) st.firstDone) (trimGrid _ st.parts)
        (st.parts.map partsPlt) _ 0 0 #[]
    rw [tnsotCorrection_trim]
    have tiles := assembleTilesCap_eq L (L.maxPackets < gridPlt st.parts)
      (tnsotCorrection st.parts st.firstDone) st.parts (numTiles mh.siz) 0 0 #[]
    rw [Array.map_empty] at tiles
    refine Eq.trans ?_ tiles.symm
    cases ok : assembleTiles L (tnsotCorrection st.parts st.firstDone) st.parts (numTiles mh.siz) 0 0 #[] with
    | error => rfl
    | ok ts =>
      have size := loop_size _ _ _ loop
      have within : ¬ L.maxPackets < gridPlt st.parts :=
        Nat.not_lt.2 (assembleTiles_grid (by simpa using size) ok)
      simp only [within, decide_false, Except.map, trim_false]

/-! ## What the bounded parser stores -/

private theorem segsPlt_drop (xs : Array TileSegment) : segsPlt (xs.map TileSegment.dropPlt) = 0 := by
  unfold segsPlt
  rw [Array.toList_map, List.map_map]
  induction xs.toList with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    cases x <;> rfl

private theorem partsPlt_drop (ps : Array TilePartHeader) : partsPlt (ps.map (·.trim true)) = 0 := by
  unfold partsPlt
  rw [Array.toList_map, List.map_map]
  induction ps.toList with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons, List.sum_cons, ih]
    exact segsPlt_drop p.segments

/-- The state of the bounded tile-part loop never holds more than `maxPackets` lengths. -/
theorem capState_stored (max : Nat) (st : State) : gridPlt (capState max st).st.parts ≤ max := by
  unfold capState
  dsimp only
  by_cases h : max < gridPlt st.parts
  · simp only [h, decide_true, trimGrid, ↓reduceIte]
    unfold gridPlt
    rw [Array.toList_map, List.map_map]
    induction st.parts.toList with
    | nil => exact Nat.zero_le _
    | cons p ps ih =>
      rw [List.map_cons, List.sum_cons, show (partsPlt ∘ _) p = 0 from partsPlt_drop p, Nat.zero_add]
      exact ih
  · simp only [h, decide_false, trimGrid, Bool.false_eq_true, ↓reduceIte]
    omega

/-- While a header is read, its segments and the `base` lengths of the earlier headers are at most
`maxPackets` lengths, or the segments hold none. -/
theorem capAcc_stored (max base : Nat) (a : TPAcc) :
    base + segsPlt (capAcc max base a).1.segments ≤ max ∨ segsPlt (capAcc max base a).1.segments = 0 := by
  unfold capAcc
  dsimp only
  by_cases h : max < base + segsPlt a.segments
  · exact .inr (by simp only [h, decide_true, trimSegs, ↓reduceIte]; exact segsPlt_drop _)
  · exact .inl (by simp only [h, decide_false, trimSegs, Bool.false_eq_true, ↓reduceIte]; omega)

/-- **Strict parsing stores at most `maxPackets` packet lengths.** This is the state after any number
of tile-parts (`fuel` and `r` are arbitrary). -/
theorem tilePartLoopCap_stored {c : Ctx} {fuel : Nat} {st : State} {r : Reader} {z : CapState}
    (size : st.parts.size = c.numTiles)
    (ok : tilePartLoopCap c fuel (capState c.limits.maxPackets st) r = .ok z) :
    gridPlt z.st.parts ≤ c.limits.maxPackets := by
  rw [tilePartLoopCap_eq c fuel st r size] at ok
  cases ref : tilePartLoop c fuel st r with
  | error => rw [ref] at ok; cases ok
  | ok s => rw [ref] at ok; cases ok; exact capState_stored ..

end JPEG2000.TilePart
