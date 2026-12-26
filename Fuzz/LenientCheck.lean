import JPEG2000.LenientImage

/-!
# Checks of a lenient decode (task 9.26)

Plan.md §4 S3 (resource bounds), S5 (strict and lenient mode); T.800 A.4 (tile-parts), B.2–B.9
(tiles, resolutions, precincts, code-blocks, packets).

`headerEscape` counts everything that `Limits` bounds in the header a decode returned. It does not
call the functions with which the decoder checks its own limits (`checkGeometry`, `checkResolutions`,
`checkMerged`, `checkWork`, `tileRect`, …): the counts are written again here from the formulas of
T.800. An error of the kind of task 9.22, a check made before a repair, therefore shows.

* `walk` counts tile-parts and markers in the input bytes, because the header does not list the
  tile-parts that were skipped.
* `passEscape` reads the packets again with the decoder's own Tier-2 step, since the result of a
  decode does not hold them, and counts the coding passes that were kept.
* `s5` compares a strict and a lenient result (`Spec/Lenient.lean`, `Spec/LenientImage.lean`).
* `kind` names the repair behind an entry of the report.

Everything here is pure, so `Tests/FuzzRegressions.lean` can test that each count is checked.
-/

namespace Fuzz.Lenient

open JPEG2000 JPEG2000.Header

/-! ## Counts -/

/-- `⌈a / b⌉`. -/
private def up (a b : Nat) : Nat := (a + (b - 1)) / b

/-- What `Limits` bounds in a header. -/
structure Counts where
  /-- Tiles of the grid. -/
  tiles : Nat := 0
  /-- Tile-component-resolutions of the grid. -/
  resolutions : Nat := 0
  /-- Code-blocks. -/
  blocks : Nat := 0
  /-- Precincts. -/
  precincts : Nat := 0
  /-- Packets: layers × precincts. -/
  packets : Nat := 0
  /-- Samples of the largest tile. -/
  tileSamples : Nat := 0
  /-- Tile-parts that were kept. -/
  parts : Nat := 0
  /-- Most tile-parts of one tile. -/
  partsOfTile : Nat := 0
  /-- Markers of the main header and of the tile-parts that were kept. -/
  markers : Nat := 0
  /-- `POC` entries of all headers. -/
  poc : Nat := 0
  /-- Packet lengths stored from `PLT` segments. -/
  lengths : Nat := 0
  /-- Most layers of a tile. -/
  layers : Nat := 0
  /-- Most decomposition levels of a tile-component. -/
  levels : Nat := 0
  deriving Repr, BEq, Inhabited

/-- Tile columns and rows (B-5). -/
def grid (s : Marker.SIZ) : Nat × Nat :=
  (up (s.xsiz.toNat - s.xtosiz.toNat) s.xtsiz.toNat, up (s.ysiz.toNat - s.ytosiz.toNat) s.ytsiz.toNat)

/-- Precincts and code-blocks of one resolution of a tile-component `[x0, x1) × [y0, y1)`, with
`k = NL − r` (B-14, B-15, B-16, B.7). -/
def blocksOf (x0 y0 x1 y1 : Nat) (p : CompParams) (r : Nat) : Nat × Nat := Id.run do
  let k := p.levels - r
  let d := 2 ^ k
  let (rx0, ry0, rx1, ry1) := (up x0 d, up y0 d, up x1 d, up y1 d)
  if rx0 ≥ rx1 || ry0 ≥ ry1 then return (0, 0)
  let pp := p.precincts.getD r ⟨15, 15⟩
  let (pw, ph) := (2 ^ pp.ppx.toNat, 2 ^ pp.ppy.toNat)
  let precincts := (up rx1 pw - rx0 / pw) * (up ry1 ph - ry0 / ph)
  -- the cells of a band's code-block grid that hold a sample; the grid refines the precincts
  let cells := fun (bx0 by0 bx1 by1 : Nat) =>
    let sub := if r = 0 then 0 else 1
    let w := 2 ^ min p.cbWidthExp (pp.ppx.toNat - sub)
    let h := 2 ^ min p.cbHeightExp (pp.ppy.toNat - sub)
    if bx0 ≥ bx1 || by0 ≥ by1 then 0 else (up bx1 w - bx0 / w) * (up by1 h - by0 / h)
  if r = 0 then return (precincts, cells rx0 ry0 rx1 ry1)
  -- HL, LH, HH: `⌈(u − 2^k · o) / 2^(k+1)⌉`; the cut-off at 0 does not change the ceiling
  let low := fun u => up u (2 * d)
  let high := fun u => up (u - d) (2 * d)
  return (precincts, cells (high x0) (low y0) (high x1) (low y1)
    + cells (low x0) (high y0) (low x1) (high y1)
    + cells (high x0) (high y0) (high x1) (high y1))

/-- Adds the headers' own counts: tile-parts, markers, `POC` entries, packet lengths. -/
def headerCounts (h : Header) : Counts := Id.run do
  let mut c : Counts := { markers := h.main.markers.size,
                          poc := h.main.poc.foldl (fun a p => a + p.entries.size) 0 }
  for tp in h.tiles do
    let ps := tp.tile.parts
    let mut own := 0
    for p in ps do
      c := { c with markers := c.markers + p.markers.size }
      for s in p.segments do
        match s with
        | .poc x => c := { c with poc := c.poc + x.entries.size }
        | .plt x => own := own + x.lengths.size
        | _ => pure ()
    c := { c with parts := c.parts + ps.size, partsOfTile := max c.partsOfTile ps.size,
                  lengths := c.lengths + max own tp.tile.plt.size }
  return c

/-- The coding of tile `t` in a header whose tiles are sorted, and the next index into them. -/
@[inline] private def codingOf (h : Header) (t j : Nat) : Coding × Nat :=
  match h.tiles[j]? with
  | some tp => if tp.index == t then (tp.coding, j + 1) else (h.defaults, j)
  | none => (h.defaults, j)

/-- Tile-component-resolutions of the grid, most layers and most levels. This is linear in the tiles
of the header, so it also returns when the grid is far too large. -/
def resolutionCounts (h : Header) : Nat × Nat × Nat := Id.run do
  let sum := fun (c : Coding) => (List.range h.siz.csiz).foldl
    (fun a i => a + (c.comps.getD i default).levels + 1) 0
  let top := fun (c : Coding) => c.comps.foldl (fun a p => max a p.levels) 0
  let (nx, ny) := grid h.siz
  let mut n := (nx * ny - h.tiles.size) * sum h.defaults
  let mut layers := h.defaults.layers
  let mut levels := top h.defaults
  for tp in h.tiles do
    n := n + sum tp.coding
    layers := max layers tp.coding.layers
    levels := max levels (top tp.coding)
  return (n, layers, levels)

/-- All counts of a header. The work is linear in the resolutions of the grid. -/
def counts (h : Header) : Counts := Id.run do
  let s := h.siz
  let (nx, ny) := grid s
  let (resolutions, layers, levels) := resolutionCounts h
  let mut c := { headerCounts h with tiles := nx * ny, resolutions, layers, levels }
  let mut j := 0
  for t in [0:nx * ny] do
    let (coding, j') := codingOf h t j
    j := j'
    let (p, q) := (t % nx, t / nx)
    let x0 := max (s.xtosiz.toNat + p * s.xtsiz.toNat) s.xosiz.toNat
    let y0 := max (s.ytosiz.toNat + q * s.ytsiz.toNat) s.yosiz.toNat
    let x1 := min (s.xtosiz.toNat + (p + 1) * s.xtsiz.toNat) s.xsiz.toNat
    let y1 := min (s.ytosiz.toNat + (q + 1) * s.ytsiz.toNat) s.ysiz.toNat
    let mut samples := 0
    for i in [0:s.csiz] do
      let k := s.components.getD i default
      let cp := coding.comps.getD i default
      let (a0, b0) := (up x0 k.dx.toNat, up y0 k.dy.toNat)
      let (a1, b1) := (up x1 k.dx.toNat, up y1 k.dy.toNat)
      samples := samples + (a1 - a0) * (b1 - b0)
      for r in [0:cp.levels + 1] do
        let (np, nb) := blocksOf a0 b0 a1 b1 cp r
        c := { c with blocks := c.blocks + nb, precincts := c.precincts + np,
                      packets := c.packets + np * coding.layers }
    c := { c with tileSamples := max c.tileSamples samples }
  return c

/-! ## Limit escapes -/

/-- Tile-parts and markers that a decoder which skips bad tile-parts has to read: the tile-parts
from `pos` on that lie inside `[pos, stop)`, one after the other by `Psot`, and in their headers the
markers up to `SOD` or to the first break. Never more than there are. -/
def walk (d : ByteArray) (pos stop : Nat) : Nat × Nat := Id.run do
  let b := fun i => (d[i]?.getD 0).toNat
  let be2 := fun i => b i * 256 + b (i + 1)
  let mut pos := pos
  let mut parts := 0
  let mut markers := 0
  for _ in [0:d.size / 14 + 1] do
    -- `Lsot = 10`; an `Isot` or `Psot` that no `SOT` may have ends the codestream
    if pos + 12 > stop || be2 pos != 0xFF90 || be2 (pos + 2) != 10 then break
    let psot := be2 (pos + 6) * 65536 + be2 (pos + 8)
    let (tp, tn) := (b (pos + 10), b (pos + 11))
    if psot < 14 || pos + psot > stop || be2 (pos + 4) == 65535 || tp == 255 then break
    if tn != 0 && tp > tn then break
    parts := parts + 1
    markers := markers + 1
    let e := pos + psot
    let mut q := pos + 12
    for _ in [0:psot] do
      if q + 2 > e || b q != 0xFF || b (q + 1) == 0 then break
      let m := b (q + 1)
      if 0x30 ≤ m && m ≤ 0x3F then
        markers := markers + 1
        q := q + 2
      else if m == 0x93 then
        markers := markers + 1
        break
      -- markers that no tile-part header has: the decoder may stop there
      else if [0x4F, 0x51, 0x55, 0x57, 0x60, 0x63, 0x90, 0x91, 0x92, 0xD9].contains m then break
      else
        let l := be2 (q + 2)
        if q + 4 > e || l < 2 || q + 2 + l > e then break
        markers := markers + 1
        q := q + 2 + l
    pos := e
  return (parts, markers)

/-- The first limit that an accepted header breaks, or a tile that is not where it should be.
`data` is the input. -/
def headerEscape (L : Limits) (data : ByteArray) (h : Header) : Option String := Id.run do
  let s := h.siz
  let over := fun (what : String) (n bound : Nat) =>
    if n > bound then some s!"{what} {n} > {bound}" else none
  let (w, hh) := (s.xsiz.toNat - s.xosiz.toNat, s.ysiz.toNat - s.yosiz.toNat)
  let (nx, ny) := grid s
  let c := headerCounts h
  let (resolutions, layers, levels) := resolutionCounts h
  let ppm := h.main.pointers.any (·.code == Marker.Code.PPM)
  let (parts, markers) :=
    -- with `PPM` a bad tile-part ends the codestream
    if ppm then (0, 0) else walk data h.main.endPos (h.codestream.start + h.codestream.len)
  -- the cheap counts first: they bound the work of `counts`
  let first := over "input bytes" data.size L.maxInputBytes
    <|> over "image side" (max w hh) L.maxImageSide
    <|> over "image area" (w * hh) L.maxImageArea
    <|> over "components" s.csiz L.maxComponents
    <|> over "tiles" (nx * ny) L.maxTiles
    <|> over "tile-components" (nx * ny * s.csiz) L.maxCodeBlocks
    <|> over "tile-component-resolutions" resolutions L.maxCodeBlocks
    <|> over "layers" layers L.maxLayers
    <|> over "decomposition levels" levels L.maxDecompLevels
    <|> over "tile-parts kept" c.parts L.maxTileParts
    <|> over "tile-parts in the input" parts L.maxTileParts
    <|> over "tile-parts of a tile" c.partsOfTile L.maxTilePartsPerTile
    <|> over "markers kept" c.markers L.maxMarkerSegments
    <|> over "markers in the input" (h.main.markers.size + markers) L.maxMarkerSegments
    <|> over "POC entries" c.poc L.maxPocEntries
    <|> over "packet lengths" c.lengths L.maxPackets
  if first.isSome then return first
  let mut last : Option Nat := none
  for tp in h.tiles do
    if tp.index ≥ nx * ny || last.any (tp.index ≤ ·) then return some s!"tile {tp.index} out of order"
    last := some tp.index
    if tp.coding.comps.size != s.csiz then return some s!"tile {tp.index}: component parameters"
    for p in tp.tile.parts do
      if p.data.offset + p.data.length > min data.size (h.codestream.start + h.codestream.len) then
        return some s!"tile {tp.index}: tile-part data outside the codestream"
  let c := counts h
  return over "code-blocks" c.blocks L.maxCodeBlocks
    <|> over "precincts" c.precincts L.maxPrecincts
    <|> over "packets" c.packets L.maxPackets
    <|> over "samples of a tile" c.tileSamples L.maxWorkSamples

/-- The component planes of an accepted image against `L` and against the geometry of `SIZ` (B-2),
at full resolution. -/
def planeEscape (L : Limits) (img : CodestreamImage) : Option String := Id.run do
  let s := img.header.siz
  if img.comps.size != s.csiz then return some s!"{img.comps.size} planes for {s.csiz} components"
  let mut bytes := 0
  let mut cells := 0
  for i in [0:s.csiz] do
    let k := s.components.getD i default
    let c := img.comps.getD i default
    let w := up s.xsiz.toNat k.dx.toNat - up s.xosiz.toNat k.dx.toNat
    let h := up s.ysiz.toNat k.dy.toNat - up s.yosiz.toNat k.dy.toNat
    if c.width != w || c.height != h || c.samples.width != w || c.samples.height != h then
      return some s!"component {i} is {c.width} × {c.height}, not {w} × {h}"
    cells := cells + w * h
    bytes := bytes + w * h * (if c.depth ≤ 8 then 1 else if c.depth ≤ 16 then 2
      else if c.depth ≤ 32 then 4 else 8)
  if cells > L.maxWorkSamples then return some s!"samples {cells} > {L.maxWorkSamples}"
  if bytes > L.maxDecodedBytes then return some s!"decoded bytes {bytes} > {L.maxDecodedBytes}"
  return none

/-- Coding passes and packets that lenient Tier-2 keeps, and the most passes of a code-block. -/
def keptPasses (L : Limits) (h : Header) (data : ByteArray) : Except Error (Nat × Nat × Nat) := do
  let (idx, _) ← JPEG2000.Lenient.chunkIndex L h {}
  let tbl := Decode.tileTable h
  let mut state := (0, 0)
  let mut out := (0, 0, 0)
  for t in [0:(grid h.siz).1 * (grid h.siz).2] do
    let (((_, tcb), _), next) ← JPEG2000.Lenient.readStepAt tbl L h data idx state t
    state := next
    if let some x := tcb then
      let (passes, most) := x.comps.foldl (fun s rs => rs.foldl (fun s ps => ps.foldl (fun s p =>
        p.bands.foldl (fun s b => b.blocks.foldl (fun (a, m) cb =>
          (a + cb.numPasses, max m cb.numPasses)) s) s) s) s) (out.1, out.2.2)
      out := (passes, out.2.1 + x.packets, most)
  return out

/-- The limits on coding passes and packets, on what was kept. The packets are read with twice the
limits on passes, so that the count decides and not the check in the decoder's step. -/
def passEscape (L : Limits) (h : Header) (data : ByteArray) : Option String :=
  let wide := { L with maxCodingPasses := 2 * L.maxCodingPasses + 1000,
                       maxPassesPerCodeBlock := 2 * L.maxPassesPerCodeBlock }
  match keptPasses wide h data with
  | .error e => some s!"Tier-2 of an accepted header fails: {e}"
  | .ok (passes, packets, most) =>
    if passes > L.maxCodingPasses then some s!"coding passes kept {passes} > {L.maxCodingPasses}"
    else if packets > L.maxPackets then some s!"packets read {packets} > {L.maxPackets}"
    else if most > L.maxPassesPerCodeBlock then
      some s!"passes of a code-block {most} > {L.maxPassesPerCodeBlock}"
    else none

/-! ## S5 -/

/-- What S5 promises about a strict and a lenient result, with a digest in place of each image:
`none` if it holds. `clean` says that the report is empty. -/
def s5 (strict : Except Error UInt64) (lenient : Except Error (UInt64 × Bool)) : Option String :=
  match strict, lenient with
  | .ok a, .ok (b, clean) =>
    if !clean then some "damage reported, strict decoding accepts"
    else if a != b then some "samples differ from strict decoding" else none
  | .ok _, .error e => some s!"strict decoding accepts, lenient fails: {e}"
  | .error e, .ok (_, clean) =>
    if e.isLimit then some s!"accepted in spite of the strict limit error: {e}"
    else if clean then some s!"empty report, strict decoding fails: {e}" else none
  | .error _, .error _ => none

/-! ## Kinds of repair -/

/-- Every name that `kind` can give. -/
def kinds : List String :=
  ["container", "codestream: no EOC", "codestream: no SOT", "codestream: PPM chunks",
    "tile-part: past the end", "tile-part: Psot = 0", "tile-part: SOT fields", "tile-part: Isot",
    "tile-part: TPsot order", "tile-part: TNsot differs", "tile-part: header", "tile: part count",
    "tile: PPT order", "tile: PLT order", "tile: packed headers", "tile: parameters",
    "packets: SOP or EPH", "packets: body", "packets: headers left over", "packets: header",
    "code-block"]

/-- The repair behind an entry of the report, by its region and the text of its error. -/
def kind (d : JPEG2000.Lenient.Damage) : String :=
  let t := toString d.error
  let has := fun (s : String) => (t.splitOn s).length > 1
  match d.region with
  | .container => "container"
  | .codestream =>
    if has "without EOC" || has "before EOC" then "codestream: no EOC"
    else if has "expected SOT or EOC" then "codestream: no SOT" else "codestream: PPM chunks"
  | .tilePart _ =>
    if has "past the end of data" then "tile-part: past the end"
    else if has "Psot = 0 but" then "tile-part: Psot = 0"
    else if has "Lsot" || has "Isot = 65535" || has "≥ 14" || has "TPsot = 255" || has "> TNsot" then
      "tile-part: SOT fields"
    else if has "Isot" then "tile-part: Isot"
    else if has "TPsot order" then "tile-part: TPsot order"
    else if has "inconsistent TNsot" then "tile-part: TNsot differs"
    else "tile-part: header"
  | .tile _ =>
    if has "TNsot =" then "tile: part count"
    else if has "Zppt" then "tile: PPT order"
    else if has "Zplt" then "tile: PLT order"
    else if has "PPM" || has "packed packet headers" then "tile: packed headers"
    else "tile: parameters"
  | .packets .. =>
    if has "left over" then "packets: headers left over"
    else if has "SOP" || has "EPH" then "packets: SOP or EPH"
    else if has "packet body" then "packets: body" else "packets: header"
  | .codeBlock .. => "code-block"

/-- How often each kind occurs among the listed regions, in the order of `kinds`. -/
def kindCounts (r : JPEG2000.Lenient.Report) : List (String × Nat) :=
  let ks := r.regions.map kind
  kinds.filterMap fun k =>
    let n := ks.foldl (fun a x => if x == k then a + 1 else a) 0
    if n == 0 then none else some (k, n)

end Fuzz.Lenient
