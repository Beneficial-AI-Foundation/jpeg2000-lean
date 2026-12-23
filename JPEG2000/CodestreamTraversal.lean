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

/-- Ordered placement of one reconstructed tile, with its saturation count. -/
@[inline] def placeOut {P T : Type} (saturated : T → Nat) (write : P → T → Except Error P)
    (s : P × Nat) (out : T) : Except Error (P × Nat) := do
  let planes ← write s.1 out
  pure (planes, s.2 + saturated out)

/-- `withTiles` with bounded parallel tile reconstruction (task 8.3b). Tier-2 stays serial in
codestream order, so the cursor, PPM chunks and cumulative pass limit are unchanged. Each
tile's reconstruction is launched once its packets are read; at most
`Parallel.transformWidth L` tiles are read ahead before their placements, in tile order. A
single tile runs on the calling thread, which would only wait for it (task 8.3d). -/
@[inline] def withTilesPar {P T α : Type} (L : Limits) (h : Header) (data : ByteArray)
    (initial : P) (tile : Nat → Option Tier2.Packet.TileCodeBlocks → Except Error T)
    (saturated : T → Nat) (write : P → T → Except Error P) (finish : P → Nat → α) :
    Except Error α := do
  let idx ← if h.ppm.segments.isEmpty then pure #[] else Tier2.Headers.ppmChunkIndex L h
  let w := Parallel.transformWidth L
  let grid := List.range (numTiles h.siz)
  let r ← if pos : 2 ≤ w ∧ 2 ≤ numTiles h.siz then
      Parallel.pipeline w (by omega) (packetStep L h data idx)
        (fun job => Task.spawn fun _ => tile job.1 job.2)
        (fun s job => job.get >>= placeOut saturated write s) grid (0, 0) (initial, 0)
    else
      Parallel.interleave (packetStep L h data idx)
        (fun s job => tile job.1 job.2 >>= placeOut saturated write s) grid (0, 0) (initial, 0)
  return finish r.2.1 r.2.2

/-- The compiled decoder runs `withTilesPar`; it returns the serial result or first error. -/
@[csimp] theorem withTiles_eq_par : @withTiles = @withTilesPar := by
  funext P T α L h data initial tile saturated write finish
  unfold withTiles withTilesPar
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

end JPEG2000.Decode
