import JPEG2000.TileDispatch

/-!
# Tile traversal and centred reconstruction
(Plan.md §§3, 5.1, 6, 7; T.800 B.2, B-12, B-14, B.9–B.12, G.1–G.3)

Keep the Tier-2 pass counter and tile-part cursor across the whole grid. Each output
stage consumes one reconstructed tile before the next tile's packets are decoded.

The compiled decoder runs `withTilesPar` (via `@[csimp]`, task 8.3b): Tier-2 reads up to
`Parallel.transformWidth L` tiles ahead while their reconstructions run as pure tasks, and
placement consumes them in tile order. `withTiles_eq_par` proves the whole result,
including the first error, equal to the serial loop that the resource proofs unfold.
-/

namespace JPEG2000.Decode

open Header TilePart

/-- Traverse the tile grid in codestream order, carrying the packet-pass budget, tile-part
cursor and output storage. Both output paths use this same Tier-2 traversal. -/
@[inline] def withTiles {P T α : Type} (L : Limits) (h : Header) (data : ByteArray)
    (initial : P) (tile : Nat → Option Tier2.Packet.TileCodeBlocks → Except Error T)
    (saturated : T → Nat) (write : P → T → Except Error P) (finish : P → Nat → α) :
    Except Error α := do
  let mut planes := initial
  let idx ← if h.ppm.segments.isEmpty then pure #[] else Tier2.Headers.ppmChunkIndex L h
  let mut passes := 0
  let mut sat := 0
  let mut j := 0
  for t in [0:numTiles h.siz] do
    let present := match h.tiles[j]? with
      | some tp => if tp.index = t then some tp else none
      | none => none
    let tcb ← match present with
      | some tp => do
        let hs ← Tier2.Headers.headerStreamAt h data tp (idx.getD j #[])
        let x ← Tier2.Headers.decodeWithStream L h data tp hs passes
        pure (some x)
      | none => pure none
    if present.isSome then j := j + 1
    if let some x := tcb then passes := passes + x.passes
    let out ← tile t tcb
    sat := sat + saturated out
    planes ← write planes out
  return finish planes sat

/-- One Tier-2 step of `withTiles`: select the tile at this grid index and tile-part cursor,
read its packets with the incoming cumulative pass count, then advance both. -/
@[inline] def packetStep (L : Limits) (h : Header) (data : ByteArray) (idx : Array (Array Nat))
    (s : Nat × Nat) (t : Nat) :
    Except Error ((Nat × Option Tier2.Packet.TileCodeBlocks) × Nat × Nat) := do
  let (passes, j) := s
  let present := match h.tiles[j]? with
    | some tp => if tp.index = t then some tp else none
    | none => none
  let tcb ← match present with
    | some tp => do
      let hs ← Tier2.Headers.headerStreamAt h data tp (idx.getD j #[])
      let x ← Tier2.Headers.decodeWithStream L h data tp hs passes
      pure (some x)
    | none => pure none
  return ((t, tcb), (match tcb with | some x => passes + x.passes | none => passes),
    if present.isSome then j + 1 else j)

/-! ### One header lookup per tile (task 9.16)

`Progression.Layout.ofHeader` searches the tile-parts for its tile. Tier-2 and the reconstruction
both call it, so an image with 65535 one-sample tiles makes 4·10⁹ comparisons. `tileTable` finds
all of them in one pass, and `onlyTile` hands each tile a header that lists only itself. -/

/-- The first entry of `h.tiles` for each tile of the grid. -/
def tileTable (h : Header) : Array (Option TileParams) :=
  h.tiles.foldr (fun tp tbl => tbl.setIfInBounds tp.index (some tp))
    (Array.replicate (numTiles h.siz) none)

/-- `tileTable` holds the result of every search. -/
theorem tileTable_get (h : Header) (t : Nat) (ht : t < numTiles h.siz) :
    (tileTable h)[t]? = some (h.tiles.find? (·.index == t)) := by
  unfold tileTable
  rw [← Array.foldr_toList, ← Array.find?_toList]
  have size (xs : List TileParams) : (xs.foldr (fun tp tbl => tbl.setIfInBounds tp.index (some tp))
      (Array.replicate (numTiles h.siz) none)).size = numTiles h.siz := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.foldr_cons, Array.size_setIfInBounds, ih]
  induction h.tiles.toList with
  | nil => simp [ht]
  | cons x xs ih =>
    rw [List.foldr_cons, Array.getElem?_setIfInBounds, List.find?_cons]
    by_cases e : x.index = t
    · simp [e, size, ht]
    · simp [e, ih, show (x.index == t) = false from beq_false_of_ne e]

/-- `h` with the tile list cut down to tile `t`, as found by `tileTable`. -/
def onlyTile (tbl : Array (Option TileParams)) (h : Header) (t : Nat) : Header :=
  match tbl[t]? with
  | some r => { h with tiles := r.toArray }
  | none => h

/-- The layout of tile `t` does not need the other tiles. -/
theorem ofHeader_onlyTile (h : Header) (t : Nat) :
    Progression.Layout.ofHeader (onlyTile (tileTable h) h t) t = Progression.Layout.ofHeader h t := by
  by_cases ht : t < numTiles h.siz
  · have same : ((h.tiles.find? (·.index == t)).toArray).find? (·.index == t) =
        h.tiles.find? (·.index == t) := by
      cases e : h.tiles.find? (·.index == t) with
      | none => rfl
      | some tp =>
        have := Array.find?_some e
        simp only [Option.toArray_some, List.find?_toArray, List.find?_cons, this]
    unfold onlyTile
    rw [tileTable_get h t ht]
    unfold Progression.Layout.ofHeader Tier2.Geometry.ofHeader
    dsimp only
    rw [same]
  · unfold Progression.Layout.ofHeader
    have siz : (onlyTile (tileTable h) h t).siz = h.siz := by unfold onlyTile; split <;> rfl
    rw [siz]
    simp only [ge_iff_le, Nat.le_of_not_lt ht, ↓reduceIte]
    rfl

/-- `packetStep` with the tile's header entry taken from `tileTable h`. -/
@[inline] def packetStepAt (tbl : Array (Option TileParams)) (L : Limits) (h : Header)
    (data : ByteArray) (idx : Array (Array Nat)) (s : Nat × Nat) (t : Nat) :
    Except Error ((Nat × Option Tier2.Packet.TileCodeBlocks) × Nat × Nat) := do
  let (passes, j) := s
  let present := match h.tiles[j]? with
    | some tp => if tp.index = t then some tp else none
    | none => none
  let tcb ← match present with
    | some tp => do
      let hs ← Tier2.Headers.headerStreamAt h data tp (idx.getD j #[])
      let x ← Tier2.Headers.decodeWithStream L (onlyTile tbl h tp.index) data tp hs passes
      pure (some x)
    | none => pure none
  return ((t, tcb), (match tcb with | some x => passes + x.passes | none => passes),
    if present.isSome then j + 1 else j)

/-- The table does not change a Tier-2 step or its error. The window bounds of `Spec.Parallel`
are stated for `packetStep` and so hold for the compiled step. -/
theorem packetStepAt_eq (L : Limits) (h : Header) (data : ByteArray) (idx : Array (Array Nat)) :
    packetStepAt (tileTable h) L h data idx = packetStep L h data idx := by
  funext s t
  unfold packetStepAt packetStep Tier2.Headers.decodeWithStream Tier2.Packet.decodeTilePacketsWith
  simp only [ofHeader_onlyTile]

/-- `Tier2.Headers.decodeWithStream` with a plan for the `POC` list (task 9.21). -/
def decodeWithStreamPlan (P : Progression.Plan) (L : Limits) (h : Header) (data : ByteArray)
    (tp : TileParams) (hs : Option Tier2.Headers.HeaderStream) (passesBefore : Nat) :
    Except Error Tier2.Packet.TileCodeBlocks := do
  let t ← Tier2.Packet.decodeTilePacketsPlan P L h data tp (hs.map (·.bytes)) passesBefore
  if let some s := hs then
    if t.headerStreamConsumed != s.bytes.size then
      throw (.malformed (.atOffset .tier2 t.headerStreamConsumed)
        s!"tile {tp.index}: {s.bytes.size - t.headerStreamConsumed} bytes of packed packet headers left over")
  return t

/-- No plan changes a tile's packets or its first error. -/
theorem decodeWithStreamPlan_eq (P : Progression.Plan) :
    decodeWithStreamPlan P = Tier2.Headers.decodeWithStream := by
  funext L h data tp hs passesBefore
  unfold decodeWithStreamPlan Tier2.Headers.decodeWithStream
  simp only [Tier2.Packet.decodeTilePacketsPlan_eq]
  rfl

/-- `packetStepAt` with the main header's plan. -/
@[inline] def packetStepPlan (P : Progression.Plan) (tbl : Array (Option TileParams)) (L : Limits)
    (h : Header) (data : ByteArray) (idx : Array (Array Nat)) (s : Nat × Nat) (t : Nat) :
    Except Error ((Nat × Option Tier2.Packet.TileCodeBlocks) × Nat × Nat) := do
  let (passes, j) := s
  let present := match h.tiles[j]? with
    | some tp => if tp.index = t then some tp else none
    | none => none
  let tcb ← match present with
    | some tp => do
      let hs ← Tier2.Headers.headerStreamAt h data tp (idx.getD j #[])
      let x ← decodeWithStreamPlan P L (onlyTile tbl h tp.index) data tp hs passes
      pure (some x)
    | none => pure none
  return ((t, tcb), (match tcb with | some x => passes + x.passes | none => passes),
    if present.isSome then j + 1 else j)

/-- No plan changes a Tier-2 step or its error. -/
theorem packetStepPlan_eq (P : Progression.Plan) (L : Limits) (h : Header) (data : ByteArray)
    (idx : Array (Array Nat)) :
    packetStepPlan P (tileTable h) L h data idx = packetStep L h data idx := by
  rw [← packetStepAt_eq]
  funext s t
  simp only [packetStepPlan, packetStepAt, decodeWithStreamPlan_eq]

/-- Ordered placement of one reconstructed tile, with its saturation count. -/
@[inline] def placeOut {P T : Type} (saturated : T → Nat) (write : P → T → Except Error P)
    (s : P × Nat) (out : T) : Except Error (P × Nat) := do
  let planes ← write s.1 out
  pure (planes, s.2 + saturated out)

/-- Samples of a full tile on the reference grid, counted for every component. Sub-sampling and
reduction only make a tile smaller. -/
def tileSamples (s : Marker.SIZ) : Nat :=
  min s.xtsiz.toNat s.xsiz.toNat * min s.ytsiz.toNat s.ysiz.toNat * s.csiz

/-- `withTiles` with bounded parallel tile reconstruction (task 8.3b). Tier-2 stays serial in
codestream order, so the cursor, PPM chunks and cumulative pass limit are unchanged. Each
tile's reconstruction is launched once its packets are read; at most
`Parallel.transformWidth L` tiles are read ahead before their placements, in tile order. A
single tile runs on the calling thread, which would only wait for it (task 8.3d), and so do
tiles too small for a task to pay (`Parallel.worthTileTask`, task 9.16). -/
@[inline] def withTilesPar {P T α : Type} (L : Limits) (h : Header) (data : ByteArray)
    (initial : P) (tile : Nat → Option Tier2.Packet.TileCodeBlocks → Except Error T)
    (saturated : T → Nat) (write : P → T → Except Error P) (finish : P → Nat → α) :
    Except Error α := do
  let idx ← if h.ppm.segments.isEmpty then pure #[] else Tier2.Headers.ppmChunkIndex L h
  let tbl := tileTable h
  let plan := Progression.Plan.ofHeader h
  let w := Parallel.transformWidth L
  let grid := List.range (numTiles h.siz)
  let r ← if pos : (2 ≤ w ∧ 2 ≤ numTiles h.siz) ∧
      Parallel.worthTileTask (tileSamples h.siz) h.siz.csiz then
      Parallel.pipeline w (by omega) (packetStepPlan plan tbl L h data idx)
        (fun job => Task.spawn fun _ => tile job.1 job.2)
        (fun s job => job.get >>= placeOut saturated write s) grid (0, 0) (initial, 0)
    else
      Parallel.interleave (packetStepPlan plan tbl L h data idx)
        (fun s job => tile job.1 job.2 >>= placeOut saturated write s) grid (0, 0) (initial, 0)
  return finish r.2.1 r.2.2

/-- The compiled decoder runs `withTilesPar`; it returns the serial result or first error. -/
@[csimp] theorem withTiles_eq_par : @withTiles = @withTilesPar := by
  funext P T α L h data initial tile saturated write finish
  unfold withTiles withTilesPar
  simp only [packetStepPlan_eq]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, ← List.range_eq_range']
  split <;>
  · refine congrArg (fun k => (_ : Except Error (Array (Array Nat))) >>= k) (funext fun idx => ?_)
    rw [Parallel.forIn_interleave (packetStep L h data idx)
      (fun s job => tile job.1 job.2 >>= placeOut saturated write s) (fun a b => (b.1, a.1, b.2, a.2)) _ ?_
      (List.range (numTiles h.siz)) (0, 0) (initial, 0)]
    · split
      · rw [Parallel.pipeline_eq _ _ _ _ _ (fun s job => tile job.1 job.2 >>= placeOut saturated write s)
          (fun _ _ => rfl)]
        cases Parallel.interleave _ _ _ _ _ <;> rfl
      · cases Parallel.interleave _ _ _ _ _ <;> rfl
    · intro t ⟨passes, j⟩ ⟨planes, sat⟩
      simp only [packetStep]
      cases sel : h.tiles[j]? with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc, placeOut]
      | some tp =>
        by_cases ix : tp.index = t
        · simp only [ix, ↓reduceIte, Option.isSome_some, pure_bind, bind_assoc, placeOut]
        · simp only [ix, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, pure_bind, bind_assoc,
            placeOut]

/-- Centred tile planes after the inverse DWT and optional inverse MCT. -/
structure CenteredTile where
  /-- Component geometry and effective parameters for this tile. -/
  layout : Progression.Layout
  /-- Effective tile coding, including the MCT flag. -/
  coding : Coding
  /-- Sources before DC level shift, in component order. -/
  sources : Array NativeOutput.Source
  /-- Blocks saturated in dequantisation. -/
  saturated : Nat

/-- Use the effective tile header for component reconstruction and native placement.
Successful checked reconstruction preserves all coefficients at the selected precision. -/
def centeredTile (L : Limits) (h : Header) (data : ByteArray) (reduce t : Nat)
    (tcb : Option Tier2.Packet.TileCodeBlocks) : Except Error CenteredTile := do
  let (g, coding) ← Progression.Layout.ofHeader h t
  let sources ← TileDispatch.tile L h data g coding tcb reduce
  return ⟨g, coding, sources, 0⟩

/-- `centeredTile` does not need the header entries of the other tiles. -/
theorem centeredTile_onlyTile (L : Limits) (h : Header) (data : ByteArray) (reduce t : Nat)
    (tcb : Option Tier2.Packet.TileCodeBlocks) :
    centeredTile L (onlyTile (tileTable h) h t) data reduce t tcb =
      centeredTile L h data reduce t tcb := by
  have same (g coding) : TileDispatch.tile L (onlyTile (tileTable h) h t) data g coding tcb reduce =
      TileDispatch.tile L h data g coding tcb reduce := by
    unfold onlyTile; split <;> rfl
  unfold centeredTile
  simp only [ofHeader_onlyTile, same]

end JPEG2000.Decode
