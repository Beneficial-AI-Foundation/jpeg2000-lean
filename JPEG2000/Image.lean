import JPEG2000.Decode
import JPEG2000.Color

/-!
# `JPEG2000.decode`: the consumer API (Plan.md §1 "What we build", §9)

Task 6.2. `decode L data opts` turns a JP2 file or a raw codestream into an `Image`: the
colour channels at full resolution in colour order, the opacity channel, the colour space
and ICC profile needed to convert, and the raw per-component planes. `Image.interleaved8` /
`Image.interleaved16` give a pixel-interleaved buffer scaled to 8 or 16 bits per sample.

## Pipeline

1. `decodeCodestream` (task 5.5): one plane per codestream component on its own grid
   (T.800 B.2, B-12, B-14 for `reduce`).
2. `Color.resolve` (task 6.1): colour space (T.800 I.5.3.3), `pclr`/`cmap` mapping
   (I.5.3.4, I.5.3.5), `cdef` layout (I.5.3.6).
3. Palette: `Color.applyMapping` (unless `applyPalette := false`; then the channels are the
   codestream components, all treated as colours, and `cdef` is not used).
4. sYCC → sRGB (`Color.syccToRgb`, T.800 Table I.10) on the three colour channels when
   `convertSycc` (the default). A raw codestream (colour space `unknown`) with three
   components of which the first has equal sub-sampling factors and the second is
   horizontally sub-sampled is taken as sYCC, the heuristic of OpenJPEG's
   `opj_decompress` (`inferSycc`; OpenJPEG applies it even to declared spaces, we only to
   `unknown`). With fewer than three colour channels no conversion is done.
5. Up-sampling to the image area on the (reduced) reference grid by **replication**: the
   output sample at reference column `X` takes the component sample whose grid cell
   contains it, `⌊X / XRsiz⌋ − ⌈XOsiz / XRsiz⌉`, clamped to the component (the first
   column for an odd origin), as `Color.chromaIndex`. This is OpenJPEG's display
   up-sampling (`opj_decompress -upsample`, and its `sycc420_to_rgb` for even origins);
   no interpolation.
6. `cdef` layout: colours in colour order, the whole-image opacity channel (`Typ` 1, or 2 =
   premultiplied), the rest as `other`.

## Bit-depth scaling for display (`interleaved8`, `interleaved16`)

Signed samples are first offset by `2^(d−1)` (so the most negative value maps to 0); then
the unsigned `d`-bit value `u` is scaled to `t` = 8 or 16 bits:

* `Scaling.linear` (default): `⌊(u·(2^t − 1) + ⌊(2^d − 1)/2⌋) / (2^d − 1)⌋`, i.e. the
  linear map of `[0, 2^d − 1]` onto `[0, 2^t − 1]` rounded to nearest (ISO 32000-2 §8.9.5:
  samples are scaled linearly over the range of their bit depth). Exact for `d = t`;
  `1 ↦ 2^t − 1` for 1-bit samples.
* `Scaling.opj`: OpenJPEG's `opj_decompress -p tS` (`scale_component`): `u >> (d − t)` when
  `d > t`, `⌊u·(2^t − 1)/(2^d − 1)⌋` when `d < t`. The two differ by at most 1.

The display scaler accepts native depths 1…38. Its unsigned input is below `2^38`,
and its 8- or 16-bit multiplier is below `2^16`. The numerator, including the rounding
term, fits in `UInt64`. Compact channels retain their four-byte buffers and fixed-width
scaling kernel. Use `Channel.get?` for exact samples or `channel.plane.compact?` to borrow an
existing `Bytes.Plane`. `Image.decodedNarrow?` exposes the original compact image records.

16-bit output is **big-endian** (most significant byte first), the order of 16-bit samples
in PDF image data (ISO 32000-2 §8.9.2). By default the alpha channel is **not** included
(`withAlpha := false`): a PDF consumer takes colour and soft mask separately
(`Image.smaskInData`).

## PDF (`/SMaskInData`, ISO 32000-2 §7.4.9, Plan.md §9)

`smaskInData img m`: for `m` = 1 or 2 the opacity channel as a soft mask (premultiplied when
`m = 2` or the file's `cdef` says so); `none` for 0, any other value, or no opacity channel.
The PDF's `/ColorSpace` override and dimension re-validation are the consumer's (safe-pdf).

## Limits

Before allocating: the image area against `maxImageArea`; the cells of all up-sampled planes
against `maxWorkSamples`; the output channels at `Header.bytesPerSample` against
`maxDecodedBytes`; an interleaved buffer against `maxDecodedBytes`. Palette and sYCC planes
are checked by `Color`. The compiled `decode` runs all checks of the display stages on channel
shapes before it builds the first channel (`checkDisplay`, task 9.15). Every loop runs on fuel
equal to a size already checked.
-/

namespace JPEG2000

open JPEG2000.Bytes JPEG2000.Header

/-- One image channel at the image's full resolution (`plane` is `width × height` of the
image): samples as decoded (after palette / colour conversion), with depth and sign. -/
structure Channel where
  /-- Bit depth of the samples (1…38). -/
  depth : Nat
  /-- Samples are signed. -/
  signed : Bool
  /-- The samples, row-major, at native precision. -/
  plane : Color.SamplePlane

instance : Inhabited Channel := ⟨{ depth := 1, signed := false, plane := Plane.zero 0 0 }⟩

/-- Read an exact channel sample after palette, colour conversion and replication. -/
def Channel.get? (c : Channel) (i : Nat) : Option Int := c.plane.get? i

/-- Borrow the component buffer for colour processing. Both storage kinds in a mixed-depth
image use their actual plane dimensions. The wide view reads through the codestream accessor. -/
def CodestreamComponent.samples : CodestreamComponent → Color.SamplePlane
  | .compact c => .compact c.plane
  | .native c => .native c

/-- Borrowing a component for colour handling preserves every exact read, including bounds. -/
theorem CodestreamComponent.samples_get? (c : CodestreamComponent) (i : Nat) :
    c.samples.get? i = c.get? i := by
  cases c <;> rfl

/-- A soft mask selected by `/SMaskInData`. -/
structure SoftMask where
  /-- The opacity samples. -/
  channel : Channel
  /-- The colour samples are premultiplied by the opacity. -/
  premultiplied : Bool

/-- Options of `decode`. -/
structure DecodeOptions where
  /-- Number of finest resolution levels to discard (OpenJPEG `-r`). -/
  reduce : Nat := 0
  /-- Apply `pclr`/`cmap` (otherwise the channels are the raw codestream components). -/
  applyPalette : Bool := true
  /-- Convert sYCC to sRGB. -/
  convertSycc : Bool := true
  /-- Take a raw codestream whose components look like sub-sampled YCC as sYCC. -/
  inferSycc : Bool := true
  deriving Repr, DecidableEq, Inhabited

/-- A decoded image (Plan.md §1 "Output"). -/
structure Image where
  /-- Width of the image area (`Xsiz − XOsiz`, at the chosen reduction). -/
  width : Nat
  /-- Height of the image area (`Ysiz − YOsiz`, at the chosen reduction). -/
  height : Nat
  /-- Left edge of the image area on the (reduced) reference grid. -/
  x0 : Nat
  /-- Top edge of the image area on the (reduced) reference grid. -/
  y0 : Nat
  /-- Colour space of `channels` (sYCC converted: `sRGB`). -/
  space : Color.ColourSpace
  /-- The colour channels in colour order (`cdef` association order), full resolution. -/
  channels : Array Channel
  /-- The whole-image opacity channel, if `cdef` defines one. -/
  alpha : Option Channel := none
  /-- The opacity is premultiplied (`cdef` `Typ` 2). -/
  premultiplied : Bool := false
  /-- Other channels (unspecified type, per-colour opacity, extra), full resolution. -/
  other : Array Channel := #[]
  /-- The restricted ICC profile (`colr` `METH` 2), copied from the input. -/
  iccProfile : Option ByteArray := none
  /-- The codestream decode: header (with the JP2 boxes) and per-component planes on their
  own grids. -/
  decoded : CodestreamImage

namespace Image

/-- The error location of this stage (colour composition). -/
def loc : Location := .at .color

/-- The raw per-component planes, each on its own grid (for consumers that want them). -/
def decodedComponents (img : Image) : Array CodestreamComponent := img.decoded.comps

/-- Borrow the original `DecodedImage` representation when every raw component has
four-byte storage. Only the component records are collected. -/
def decodedNarrow? (img : Image) : Option DecodedImage := do
  let comps ← img.decoded.comps.mapM fun c => do
    match c with
    | .compact d => return d
    | .native _ =>
      let plane ← c.samples.compact?
      return { x0 := c.x0, y0 := c.y0, width := c.width, height := c.height,
               dx := c.dx, dy := c.dy, depth := c.depth, signed := c.signed, plane }
  return { header := img.decoded.header, reduce := img.decoded.reduce, comps,
           saturatedBlocks := img.decoded.saturatedBlocks }

/-! ## Up-sampling to the reference grid -/

/-- Fills `dst[i] = src[iy[i / w] · src.width + ix[i % w]]` for `i = i₀ …` (fuel `k`). -/
def upLoop (src : Plane) (w : Nat) (ix iy : Array Nat) (dst : Plane) (i : Nat) : Nat → Plane
  | 0 => dst
  | k + 1 =>
    if h : i < dst.width * dst.height then
      let v := (src.get? (iy.getD (i / w) 0 * src.width + ix.getD (i % w) 0)).getD 0
      upLoop src w ix iy (dst.set i v h) (i + 1) k
    else dst

/-- A channel is already at the image resolution (no up-sampling needed). -/
def atFullRes (w h : Nat) (c : Color.Channel) : Bool :=
  c.format.dx == 1 && c.format.dy == 1 && c.plane.width == w && c.plane.height == h

/-- The channel on the `w × h` image area with origin `(ox, oy)` on the reference grid, by
replication (see the module doc). Full-resolution channels share their source. Replication
fills a compact plane or indexes the wide source through a view. The caller has checked
the output cells against `maxWorkSamples`. -/
def upsample (ox oy w h : Nat) (c : Color.Channel) : Except Error Color.SamplePlane := do
  if atFullRes w h c then return c.plane
  let p := c.plane
  if w * h > 0 && p.width * p.height == 0 then
    throw (.unsupported loc "a component has no samples inside the image area")
  let ix := Color.chromaIndex ox 1 c.format.dx p.width w
  let iy := Color.chromaIndex oy 1 c.format.dy p.height h
  match p.compact? with
  | some src => return .compact (upLoop src w ix iy (Plane.zero w h) 0 (w * h))
  | none =>
    return .view w h fun i => (p.get? (iy.getD (i / w) 0 * p.width + ix.getD (i % w) 0)).getD 0

/-! ## Colour -/

/-- OpenJPEG's (`opj_decompress`) test for a three-component image to be sYCC: component 0
has `XRsiz = YRsiz` and component 1 is horizontally sub-sampled. -/
def looksSycc (comps : Array CodestreamComponent) : Bool :=
  match comps[0]?, comps[1]? with
  | some c0, some c1 => comps.size == 3 && c0.dx == c0.dy && c1.dx != 1
  | _, _ => false

/-- Converts the three colour channels (`colours`) from sYCC to sRGB in place; leaves the
channels as they are (and the space sYCC) when there are not exactly three colours. -/
def convertSycc (L : Limits) (ox oy : Nat) (colours : Array Nat)
    (chans : Array Color.Channel) : Except Error (Color.ColourSpace × Array Color.Channel) := do
  match colours.toList with
  | [iy, icb, icr] =>
    let some y := chans[iy]? | throw (.malformed loc "sYCC: luma channel missing")
    let some cb := chans[icb]? | throw (.malformed loc "sYCC: Cb channel missing")
    let some cr := chans[icr]? | throw (.malformed loc "sYCC: Cr channel missing")
    let (r, g, b) ← Color.syccToRgb L ox oy y cb cr
    return (.sRGB, ((chans.setIfInBounds iy r).setIfInBounds icb g).setIfInBounds icr b)
  | _ => return (.sYCC, chans)

/-- The channel at index `i` of the composed channels. -/
def pick (full : Array Channel) (i : Nat) : Except Error Channel :=
  match full[i]? with
  | some c => .ok c
  | none => .error (.malformed loc s!"channel {i} missing")

end Image

open Image in
/-- **Decodes a JP2 file or a raw JPEG 2000 codestream** into an `Image` (Plan.md §1): the
pipeline of the module doc. Every stage's error propagates; every allocation is checked
against `L` first. -/
def decode (L : Limits) (data : ByteArray) (opts : DecodeOptions := {}) :
    Except Error Image := do
  let d ← decodeCodestream L data opts.reduce
  let siz := d.header.siz
  let hdr? := d.header.container.bind (·.header)
  let info ← Color.resolve L data hdr? siz.components
  let comps : Array Color.Channel := d.comps.map fun c =>
    { plane := c.samples, format := { depth := c.depth, signed := c.signed, dx := c.dx, dy := c.dy } }
  -- palette and channel layout
  let (mapping, layout) :=
    if opts.applyPalette || info.mapping.palette.isNone then (info.mapping, info.layout)
    else (Color.identityMapping comps.size,
          ({ colours := (List.range comps.size).toArray } : Color.ChannelLayout))
  let chans ← Color.applyMapping L mapping comps
  -- the image area on the (reduced) reference grid
  let r := Assemble.reduceRect (imageRect siz) opts.reduce
  let (ox, oy, w, h) := (r.x0, r.y0, r.width, r.height)
  L.check loc .imageArea (w * h)
  -- colour space, sYCC
  let space := if info.space == .unknown && opts.inferSycc && looksSycc d.comps then .sYCC
    else info.space
  let (space, chans) ←
    if space == .sYCC && opts.convertSycc then convertSycc L ox oy layout.colours chans
    else pure (space, chans)
  -- up-sampling, after checking what it allocates and the size of the output
  let upCells := chans.foldl (fun a c => if atFullRes w h c then a else a + w * h) 0
  L.check loc .workSamples upCells
  L.check loc .decodedBytes
    (chans.foldl (fun a c => a + w * h * bytesPerSample c.format.depth) 0)
  let full ← chans.mapM fun c => do
    let plane ← upsample ox oy w h c
    pure ({ depth := c.format.depth, signed := c.format.signed, plane } : Channel)
  let channels ← layout.colours.mapM (pick full)
  let alpha ← match layout.alpha with
    | some i => some <$> pick full i
    | none => pure none
  let other ← layout.other.mapM (pick full)
  let iccProfile := match info.space with
    | .icc pr => some (data.extract pr.start (pr.start + pr.len))
    | _ => none
  return { width := w, height := h, x0 := ox, y0 := oy, space, channels, alpha,
           premultiplied := layout.alpha.isSome && layout.premultiplied, other, iccProfile,
           decoded := d }

/-! ## Refusing before anything is built (task 9.15)

`decode` finds an excess of up-sampled cells or output bytes only after it has built the palette
channels and converted sYCC. The compiled `decodeFast` first runs the same stages on channel
*shapes* (`Color.Shape`: grid size and format), which costs one pass over the channels.
`checkDisplay_eq` proves that this gives the same verdict and the same error as the stages
themselves, and `decode_eq_fast` that every result and every error of `decode` is unchanged. -/

namespace Image

/-- `atFullRes` of a channel with the given shape. -/
def Shape.atFullRes (w h : Nat) (s : Color.Shape) : Bool :=
  s.format.dx == 1 && s.format.dy == 1 && s.width == w && s.height == h

/-- The shapes of the channels `convertSycc` returns, or its error. -/
def convertShapes (L : Limits) (colours : Array Nat) (shapes : Array Color.Shape) :
    Except Error (Array Color.Shape) := do
  match colours.toList with
  | [iy, icb, icr] =>
    let some y := shapes[iy]? | throw (.malformed loc "sYCC: luma channel missing")
    let some cb := shapes[icb]? | throw (.malformed loc "sYCC: Cb channel missing")
    let some cr := shapes[icr]? | throw (.malformed loc "sYCC: Cr channel missing")
    let s ← Color.syccShape L y cb cr
    return ((shapes.setIfInBounds iy s).setIfInBounds icb s).setIfInBounds icr s
  | _ => return shapes

/-- The checks of up-sampling to `w × h`: replicated cells, output bytes, empty components. -/
def checkShapes (L : Limits) (w h : Nat) (shapes : Array Color.Shape) : Except Error Unit := do
  L.check loc .workSamples
    (shapes.foldl (fun a s => if Shape.atFullRes w h s then a else a + w * h) 0)
  L.check loc .decodedBytes
    (shapes.foldl (fun a s => a + w * h * bytesPerSample s.format.depth) 0)
  if shapes.any (fun s => !Shape.atFullRes w h s && (w * h > 0 && s.width * s.height == 0)) then
    throw (.unsupported loc "a component has no samples inside the image area")

/-- The codestream components as channels on their own grids. -/
def rawChannels (d : CodestreamImage) : Array Color.Channel := d.comps.map fun c =>
  { plane := c.samples, format := { depth := c.depth, signed := c.signed, dx := c.dx, dy := c.dy } }

/-- The mapping and channel layout the options select. -/
def selection (opts : DecodeOptions) (d : CodestreamImage) (info : Color.Info) :
    Color.Mapping × Color.ChannelLayout :=
  if opts.applyPalette || info.mapping.palette.isNone then (info.mapping, info.layout)
  else (Color.identityMapping (rawChannels d).size,
        { colours := (List.range (rawChannels d).size).toArray })

/-- The colour space before conversion (declared or inferred). -/
def sourceSpace (opts : DecodeOptions) (d : CodestreamImage) (info : Color.Info) :
    Color.ColourSpace :=
  if info.space == .unknown && opts.inferSycc && looksSycc d.comps then .sYCC else info.space

/-- The image area on the reduced reference grid. -/
def imageArea (opts : DecodeOptions) (d : CodestreamImage) : Rect :=
  Assemble.reduceRect (imageRect d.header.siz) opts.reduce

/-- Checks and up-samples the channels to the image area `r`. -/
def fullPlanes (L : Limits) (r : Rect) (q : Color.ColourSpace × Array Color.Channel) :
    Except Error (Color.ColourSpace × Array Channel) := do
  L.check loc .workSamples
    (q.2.foldl (fun a c => if atFullRes r.width r.height c then a else a + r.width * r.height) 0)
  L.check loc .decodedBytes
    (q.2.foldl (fun a c => a + r.width * r.height * bytesPerSample c.format.depth) 0)
  let full ← q.2.mapM fun c => do
    let plane ← upsample r.x0 r.y0 r.width r.height c
    pure ({ depth := c.format.depth, signed := c.format.signed, plane } : Channel)
  return (q.1, full)

/-- The stages of `decode` that build samples: mapping, sYCC conversion and up-sampling. -/
def displayPlanes (L : Limits) (opts : DecodeOptions) (d : CodestreamImage) (info : Color.Info) :
    Except Error (Color.ColourSpace × Array Channel) := do
  let chans ← Color.applyMapping L (selection opts d info).1 (rawChannels d)
  let r := imageArea opts d
  L.check loc .imageArea (r.width * r.height)
  let space := sourceSpace opts d info
  if space == .sYCC && opts.convertSycc then
    fullPlanes L r (← convertSycc L r.x0 r.y0 (selection opts d info).2.colours chans)
  else fullPlanes L r (space, chans)

/-- The verdict of `displayPlanes` from the shapes alone (`checkDisplay_eq`). -/
def checkDisplay (L : Limits) (opts : DecodeOptions) (d : CodestreamImage) (info : Color.Info) :
    Except Error Unit := do
  let shapes ← Color.mappingShapes L (selection opts d info).1 (rawChannels d)
  let r := imageArea opts d
  L.check loc .imageArea (r.width * r.height)
  if sourceSpace opts d info == .sYCC && opts.convertSycc then
    checkShapes L r.width r.height (← convertShapes L (selection opts d info).2.colours shapes)
  else checkShapes L r.width r.height shapes

private theorem convertSycc_shape (L : Limits) (ox oy : Nat) (colours : Array Nat)
    (chans : Array Color.Channel) :
    (convertSycc L ox oy colours chans).map (·.2.map Color.Channel.shape) =
      convertShapes L colours (chans.map Color.Channel.shape) := by
  unfold convertSycc convertShapes
  split
  · rename_i iy icb icr _
    simp only [Array.getElem?_map]
    cases chans[iy]? with
    | none => rfl
    | some y =>
      cases chans[icb]? with
      | none => rfl
      | some cb =>
        cases chans[icr]? with
        | none => rfl
        | some cr =>
          have h := Color.syccToRgb_shape L ox oy y cb cr
          simp only [Option.map_some]
          cases hq : Color.syccToRgb L ox oy y cb cr <;>
            cases hs : Color.syccShape L y.shape cb.shape cr.shape <;>
            simp only [hq, hs, Except.map, reduceCtorEq, Except.error.injEq, Except.ok.injEq,
              Prod.mk.injEq] at h
          · subst h; rfl
          · obtain ⟨h1, h2, h3⟩ := h
            simp [bind, Except.bind, pure, Except.pure, Except.map, Array.map_setIfInBounds, h1, h2, h3]
  · rfl

private theorem mapM_verdict {α β : Type} (f : α → Except Error β) (bad : α → Bool) (e : Error)
    (hf : ∀ a, (f a).map (fun _ => ()) = if bad a then .error e else .ok ()) (xs : Array α) :
    (xs.mapM f).map (fun _ => ()) = if xs.any bad then .error e else .ok () := by
  rw [Array.mapM_eq_mapM_toList, ← Array.any_toList]
  have go (l : List α) : (l.mapM f).map (fun _ => ()) = if l.any bad then .error e else .ok () := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      have ha := hf a
      rw [List.mapM_cons, List.any_cons]
      cases h : f a <;> cases hb : bad a <;>
        simp only [h, hb, Except.map, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
          Except.error.injEq] at ha
      · subst ha; rfl
      · rw [Bool.false_or, ← ih]
        simp only [bind, Except.bind]
        cases l.mapM f <;> rfl
  rw [← go]
  cases xs.toList.mapM f <;> rfl

private theorem upsample_verdict (ox oy w h : Nat) (c : Color.Channel) :
    (do let plane ← upsample ox oy w h c
        pure ({ depth := c.format.depth, signed := c.format.signed, plane } : Channel) :
      Except Error Channel).map (fun _ => ()) =
      if !Shape.atFullRes w h c.shape && (w * h > 0 && c.shape.width * c.shape.height == 0) then
        .error (.unsupported loc "a component has no samples inside the image area") else .ok () := by
  have full : Shape.atFullRes w h c.shape = atFullRes w h c := rfl
  rw [full]
  simp only [upsample, Color.Channel.shape]
  cases atFullRes w h c with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
    split
    · rfl
    · cases c.plane.compact? <;> rfl

private theorem fullPlanes_verdict (L : Limits) (r : Rect)
    (q : Color.ColourSpace × Array Color.Channel) :
    (fullPlanes L r q).map (fun _ => ()) =
      checkShapes L r.width r.height (q.2.map Color.Channel.shape) := by
  have h := mapM_verdict _ _ _ (upsample_verdict r.x0 r.y0 r.width r.height) q.2
  unfold fullPlanes checkShapes
  simp only [Array.foldl_map, Array.any_map, Function.comp_def]
  have cells : (fun a (c : Color.Channel) => if Shape.atFullRes r.width r.height c.shape then a
      else a + r.width * r.height) =
      fun a c => if atFullRes r.width r.height c then a else a + r.width * r.height := rfl
  have bytes : (fun a (c : Color.Channel) =>
      a + r.width * r.height * bytesPerSample c.shape.format.depth) =
      fun a c => a + r.width * r.height * bytesPerSample c.format.depth := rfl
  rw [cells, bytes]
  cases L.check loc .workSamples (q.2.foldl (fun a c => if atFullRes r.width r.height c then a
    else a + r.width * r.height) 0) with
  | error => rfl
  | ok u =>
    cases L.check loc .decodedBytes (q.2.foldl (fun a c =>
      a + r.width * r.height * bytesPerSample c.format.depth) 0) with
    | error => rfl
    | ok v =>
      have lift {α β : Type} (x : Except Error α) (f : α → β) :
          (x >>= fun a => pure (f a)).map (fun _ => ()) = x.map (fun _ => ()) := by cases x <;> rfl
      refine (lift _ _).trans (h.trans ?_)
      split <;> rfl

/-- `checkDisplay` succeeds exactly when the stages that build samples do, and otherwise
gives their error. -/
theorem checkDisplay_eq (L : Limits) (opts : DecodeOptions) (d : CodestreamImage)
    (info : Color.Info) :
    (displayPlanes L opts d info).map (fun _ => ()) = checkDisplay L opts d info := by
  unfold displayPlanes checkDisplay
  rw [← Color.applyMapping_shape]
  cases Color.applyMapping L (selection opts d info).1 (rawChannels d) with
  | error => rfl
  | ok mapped =>
    generalize imageArea opts d = r
    simp only [bind, Except.bind, Except.map]
    cases L.check loc .imageArea (r.width * r.height) with
    | error => rfl
    | ok u =>
      by_cases active : (sourceSpace opts d info == .sYCC && opts.convertSycc) = true
      · simp only [active, ↓reduceIte, ← convertSycc_shape L r.x0 r.y0]
        cases convertSycc L r.x0 r.y0 (selection opts d info).2.colours mapped with
        | error => rfl
        | ok q => exact fullPlanes_verdict L r q
      · simp only [active]
        exact fullPlanes_verdict L r (_, mapped)

/-- The last stage of `decode`: the channels in layout order and the ICC profile. -/
def compose (data : ByteArray) (opts : DecodeOptions) (d : CodestreamImage) (info : Color.Info)
    (p : Color.ColourSpace × Array Channel) : Except Error Image := do
  let layout := (selection opts d info).2
  let r := imageArea opts d
  let channels ← layout.colours.mapM (pick p.2)
  let alpha ← match layout.alpha with
    | some i => some <$> pick p.2 i
    | none => pure none
  let other ← layout.other.mapM (pick p.2)
  let iccProfile := match info.space with
    | .icc pr => some (data.extract pr.start (pr.start + pr.len))
    | _ => none
  return { width := r.width, height := r.height, x0 := r.x0, y0 := r.y0, space := p.1, channels,
           alpha, premultiplied := layout.alpha.isSome && layout.premultiplied, other, iccProfile,
           decoded := d }

end Image

open Image in
/-- `decode` with `checkDisplay` before the first palette channel. -/
def decodeFast (L : Limits) (data : ByteArray) (opts : DecodeOptions := {}) :
    Except Error Image := do
  let d ← decodeCodestream L data opts.reduce
  let info ← Color.resolve L data (d.header.container.bind (·.header)) d.header.siz.components
  checkDisplay L opts d info
  compose data opts d info (← displayPlanes L opts d info)

open Image in
/-- The compiled `decode` refuses from the shapes; results and errors are those of `decode`,
so every statement about `decode` applies unchanged. -/
@[csimp] theorem decode_eq_fast : @decode = @decodeFast := by
  funext L data opts
  have staged : decode L data opts = (do
      let d ← decodeCodestream L data opts.reduce
      let info ← Color.resolve L data (d.header.container.bind (·.header)) d.header.siz.components
      displayPlanes L opts d info >>= compose data opts d info) := by
    unfold decode
    refine congrArg (Except.bind _) (funext fun d => ?_)
    refine congrArg (Except.bind _) (funext fun info => ?_)
    unfold displayPlanes
    cases ho : (opts.applyPalette || info.mapping.palette.isNone)
    all_goals
      simp only [selection, sourceSpace, ho, Bool.false_eq_true, ↓reduceIte, bind_assoc]
      refine congrArg (Except.bind _) (funext fun chans => ?_)
      refine congrArg (Except.bind _) (funext fun _ => ?_)
      generalize (if info.space == .unknown && opts.inferSycc && looksSycc d.comps
        then Color.ColourSpace.sYCC else info.space) = space
      have tail := funext fun p => show compose data opts d info p = _ by
        unfold compose selection; simp only [ho, Bool.false_eq_true, ↓reduceIte]; rfl
      rw [show compose data opts d info = _ from tail]
      cases (space == .sYCC && opts.convertSycc) <;>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind, fullPlanes] <;>
        cases info.layout.alpha <;> rfl
  rw [staged]
  unfold decodeFast
  refine congrArg (Except.bind _) (funext fun d => ?_)
  refine congrArg (Except.bind _) (funext fun info => ?_)
  rw [← checkDisplay_eq]
  cases displayPlanes L opts d info <;> rfl

/-! ## Display of a decoded codestream (task 9.3b) -/

namespace Image

/-- The part of `decode` after the codestream: colour space, palette, sYCC conversion,
up-sampling and channel layout for the planes `d`. `checkDisplay` refuses an excess from the
channel shapes first. `decode` (`decode_eq_display`) and `decodeLenient` both run it. -/
def display (L : Limits) (data : ByteArray) (opts : DecodeOptions) (d : CodestreamImage) :
    Except Error Image := do
  let info ← Color.resolve L data (d.header.container.bind (·.header)) d.header.siz.components
  checkDisplay L opts d info
  compose data opts d info (← displayPlanes L opts d info)

end Image

/-- Strict decoding is the codestream decoder followed by `Image.display`. -/
theorem decode_eq_display (L : Limits) (data : ByteArray) (opts : DecodeOptions) :
    decode L data opts = (decodeCodestream L data opts.reduce >>= Image.display L data opts) := by
  rw [decode_eq_fast]
  rfl

/-! ## Bit-depth scaling and interleaving -/

/-- How samples are scaled to the output depth (see the module doc). -/
inductive Scaling where
  /-- Linear map of the full ranges, rounded to nearest (default). -/
  | linear
  /-- OpenJPEG's `opj_decompress -p tS`: shift down, `⌊·⌋` linear up. -/
  | opj
  deriving Repr, DecidableEq, Inhabited

/-- The scaling of an unsigned `d`-bit value `u ≤ 2^d − 1` to `t` bits, on `Nat` (the
specification of `Scaler.apply`). -/
def scaleNat (mode : Scaling) (d t u : Nat) : Nat :=
  if d == t then u
  else match mode with
    | .linear => (u * (2 ^ t - 1) + (2 ^ d - 1) / 2) / (2 ^ d - 1)
    | .opj => if d > t then u / 2 ^ (d - t) else u * (2 ^ t - 1) / (2 ^ d - 1)

/-- Linear scaling stays within the output range. -/
theorem scaleNat_linear_le (d t u : Nat) (hu : u ≤ 2 ^ d - 1) :
    scaleNat .linear d t u ≤ 2 ^ t - 1 := by
  unfold scaleNat
  split
  · rename_i hdt
    have : d = t := by simpa using hdt
    subst this; exact hu
  · simp only
    by_cases h0 : 2 ^ d - 1 = 0
    · rw [h0, Nat.div_zero]; exact Nat.zero_le _
    · apply (Nat.div_le_iff_le_mul_add_pred (by omega)).2
      have h1 : u * (2 ^ t - 1) ≤ (2 ^ d - 1) * (2 ^ t - 1) := Nat.mul_le_mul_right _ hu
      have h2 : (2 ^ d - 1) / 2 ≤ 2 ^ d - 1 - 1 := by omega
      omega

/-- Precomputed `UInt64` parameters scaling one channel to `t` bits. -/
structure Scaler where
  /-- Offset added first (`2^(d−1)` for signed samples, else 0). -/
  off : Int64
  /-- Largest input value `2^d − 1`. -/
  maxIn : Int64
  /-- Identity (`d = t`). -/
  ident : Bool
  /-- Shift down by `shift` (OpenJPEG mode, `d > t`). -/
  down : Bool
  /-- The shift amount `d − t`. -/
  shift : UInt64
  /-- Numerator factor `2^t − 1`. -/
  mul : UInt64
  /-- Rounding term (`⌊(2^d − 1)/2⌋` linear, 0 OpenJPEG). -/
  half : UInt64
  /-- Denominator `2^d − 1` (≥ 1). -/
  den : UInt64

/-- The scaler of a channel of depth `d` (1…38) and sign `s` to `t` bits. -/
def Scaler.make (mode : Scaling) (d : Nat) (s : Bool) (t : Nat) : Scaler :=
  let den := max 1 (2 ^ d - 1)
  { off := if s then Int64.ofNat (2 ^ (d - 1)) else 0
    maxIn := Int64.ofNat den
    ident := d == t
    down := mode == .opj && d > t
    shift := (d - t).toUInt64
    mul := (2 ^ t - 1).toUInt64
    half := if mode == .linear then (den / 2).toUInt64 else 0
    den := den.toUInt64 }

@[inline] private def Scaler.scaleUnsigned (s : Scaler) (u : UInt64) : UInt64 :=
  if s.ident then u
  else if s.down then u >>> s.shift
  else (u * s.mul + s.half) / s.den

/-- Scales a narrow component sample after adding its signed offset and clamping. -/
@[inline] def Scaler.apply (s : Scaler) (v : Int32) : UInt64 :=
  let x := v.toInt64 + s.off
  let u := if x < 0 then 0 else if x > s.maxIn then s.maxIn.toUInt64 else x.toUInt64
  s.scaleUnsigned u

/-- Scales an exact native component sample, including 38-bit signed or unsigned values.
Offset and clamp precede conversion to the unsigned fixed-width display kernel. -/
@[inline] def Scaler.applyNative (s : Scaler) (v : Int) : UInt64 :=
  let u := min s.maxIn.toInt.toNat (v + s.off.toInt).toNat
  s.scaleUnsigned u.toUInt64

private theorem scaleUnsigned_make (mode : Scaling) {d t u : Nat} (s : Bool)
    (hd : 1 ≤ d) (hd' : d ≤ 38) (ht : t ≤ 16) (hu : u ≤ 2^d - 1) :
    ((Scaler.make mode d s t).scaleUnsigned u.toUInt64).toNat = scaleNat mode d t u := by
  have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  have h38 := Nat.pow_le_pow_right (by decide : 0 < 2) hd'
  have h16 := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have den : max 1 (2^d - 1) = 2^d - 1 := Nat.max_eq_right (by omega)
  have mul : u * (2^t - 1) ≤ (2^38) * (2^16) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hu64 : u < 2^64 := by omega
  have hd64 : 2^d - 1 < 2^64 := by omega
  have ht64 : 2^t - 1 < 2^64 := by omega
  have hh64 : (2^d - 1) / 2 < 2^64 := by omega
  have hm64 : u * (2^t - 1) < 2^64 := by omega
  have ha64 : u * (2^t - 1) + (2^d - 1) / 2 < 2^64 := by omega
  have hs64 : d - t < 64 := by omega
  have hs' : d - t < 2^64 := by omega
  cases mode <;> by_cases he : d = t <;> by_cases hdown : t < d <;>
    simp [Scaler.make, Scaler.scaleUnsigned, scaleNat, he, hdown, den, UInt64.toNat_add,
      UInt64.toNat_mul, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt hu64, Nat.mod_eq_of_lt hd64, Nat.mod_eq_of_lt ht64,
      Nat.mod_eq_of_lt hh64, Nat.mod_eq_of_lt hm64, Nat.mod_eq_of_lt ha64,
      Nat.mod_eq_of_lt hs64, Nat.mod_eq_of_lt hs']

/-- For every admitted component depth through 38 bits and output depth up to 16,
native display scaling equals clamping and the mathematical scaling formula. -/
theorem Scaler.applyNative_make_eq (mode : Scaling) {d t : Nat} (s : Bool) (v : Int)
    (hd : 1 ≤ d) (hd' : d ≤ 38) (ht : t ≤ 16) :
    ((Scaler.make mode d s t).applyNative v).toNat =
      scaleNat mode d t (min (2^d - 1) (v + (if s then (2 : Int)^(d - 1) else 0)).toNat) := by
  have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  have h38 := Nat.pow_le_pow_right (by decide : 0 < 2) hd'
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show d - 1 ≤ 38 by omega)
  have den : max 1 (2^d - 1) = 2^d - 1 := Nat.max_eq_right (by omega)
  have cast (x : Nat) (hx : x ≤ 2^38) : (Int64.ofNat x).toInt = x := by
    change (Int64.ofInt (x : Int)).toInt = _
    exact Int64.toInt_ofInt_of_le (by omega) (by omega)
  have hoff : (Scaler.make mode d s t).off.toInt = (if s then (2 : Int)^(d - 1) else 0) := by
    cases s <;> simp [Scaler.make, cast _ hpow]
  have hmax : (Scaler.make mode d s t).maxIn.toInt.toNat = 2^d - 1 := by
    simp [Scaler.make, den, cast _ (show 2^d - 1 ≤ 2^38 by omega)]
  simp only [Scaler.applyNative, hmax, hoff]
  exact scaleUnsigned_make mode s hd hd' ht (Nat.min_le_left ..)

/-- Appends pixel `i` of each channel, using the selected sample-reading kernel. -/
@[specialize] def pushPixel {P : Type} (sample : P → Scaler → Nat → UInt64)
    (wide : Bool) (i : Nat) (out : ByteArray) : List (P × Scaler) → ByteArray
  | [] => out
  | (p, s) :: rest =>
    let u := sample p s i
    let out := if wide then (out.push (u >>> 8).toUInt8).push u.toUInt8 else out.push u.toUInt8
    pushPixel sample wide i out rest

/-- Appends pixels starting at `i`. The compact and native kernels specialize this loop. -/
@[specialize] def interleaveLoop {P : Type} (sample : P → Scaler → Nat → UInt64)
    (wide : Bool) (cs : List (P × Scaler)) (out : ByteArray) (i : Nat) : Nat → ByteArray
  | 0 => out
  | k + 1 => interleaveLoop sample wide cs (pushPixel sample wide i out cs) (i + 1) k

/-- Interleaves `width × height` channels into one buffer of 8-bit (`wide = false`) or
16-bit big-endian (`wide = true`) samples, pixel by pixel, channels in the given order, each
scaled by `mode`. The buffer size is checked against `maxDecodedBytes` first; every plane must
be `width × height`. -/
def interleave (L : Limits) (width height : Nat) (chs : Array Channel) (wide : Bool)
    (mode : Scaling := .linear) : Except Error ByteArray := do
  for c in chs do
    if c.plane.width != width || c.plane.height != height then
      throw (.malformed Image.loc "channel size differs from the image size")
  let n := width * height
  let size := n * chs.size * (if wide then 2 else 1)
  L.check Image.loc .decodedBytes size
  let t := if wide then 16 else 8
  let cs := chs.toList.map fun c => (c.plane, Scaler.make mode c.depth c.signed t)
  let out := ByteArray.emptyWithCapacity size
  if h : cs.all (fun c => c.1.compact?.isSome) then
    let planes := cs.attach.map fun ⟨c, hc⟩ => (c.1.compact?.get (List.all_eq_true.mp h c hc), c.2)
    return interleaveLoop (fun p s i => s.apply ((p.get? i).getD 0)) wide planes out 0 n
  return interleaveLoop (fun p s i => s.applyNative ((p.get? i).getD 0)) wide cs out 0 n

/-! ### Interleaving at machine-word offsets (task 8.2l)

`interleaveLoop` appends one byte at a time and walks the channel list for every pixel, with
`Nat` plane indices. The compiled `interleaveFast` allocates the output once and fills it one
*byte column* at a time: column `c` of `K` holds the output bytes `c, c + K, c + 2K, …`, one per
pixel, read from one plane (8-bit output has one column per channel, 16-bit output two). The
columns of `columnBlock` pixels are filled together to stay in cache. `interleave_eq_fast`
proves the two equal and swaps the fast one in (`@[csimp]`); wide planes, views, and outputs of
4 GiB keep `interleaveLoop`. -/

/-- One byte column of the output: the plane, its scaler, and the right shift that selects the
byte of the scaled sample. -/
abbrev ByteColumn := Plane × Scaler × UInt64

/-- The output byte of a cell. -/
@[inline] def columnByte (s : Scaler) (sh : UInt64) (v : Int32) : UInt8 := (s.apply v >>> sh).toUInt8

/-- Writes `g` of the cells at byte offsets `o, o + 4, … < e` of `a` to the bytes
`j, j + step, …` of `out`, in place. `i` in `inv` is the pixel index. -/
@[specialize] def fillColumn (g : Int32 → UInt8) {K c m S : Nat} (a : ByteArray) (e step : USize)
    (ha : a.size < USize.size) (he : e.toNat = 4 * m) (hm : 4 * m ≤ a.size)
    (hK : step.toNat = K) (hc : c < K) (hS : m * K ≤ S) (hz : S + K < USize.size)
    (out : { b : ByteArray // b.size = S }) (o j : USize)
    (inv : ∃ i, i ≤ m ∧ o.toNat = 4 * i ∧ j.toNat = i * K + c) : { b : ByteArray // b.size = S } :=
  if lt : o < e then
    have h : o.toNat + 4 ≤ a.size := by
      have := USize.lt_iff_toNat_lt.mp lt
      obtain ⟨i, _, _, _⟩ := inv; omega
    have hj : j.toNat < S := by
      have := USize.lt_iff_toNat_lt.mp lt
      obtain ⟨i, _, h1, h2⟩ := inv
      have h3 : (i + 1) * K ≤ m * K := Nat.mul_le_mul_right K (by omega)
      rw [Nat.succ_mul] at h3; omega
    fillColumn g a e step ha he hm hK hc hS hz
      ⟨out.1.uset j (g (loadCell a o h ha)) (by rw [out.2]; exact hj),
        (Array.size_set ..).trans out.2⟩ (o + 4) (j + step) (by
        have := USize.lt_iff_toNat_lt.mp lt
        obtain ⟨i, _, h1, h2⟩ := inv
        refine ⟨i + 1, by omega, by rw [offset_next h ha]; omega, ?_⟩
        rw [offset_add (n := S + K) (by omega) hz, Nat.succ_mul]; omega)
  else out
termination_by e.toNat - o.toNat
decreasing_by
  have := USize.lt_iff_toNat_lt.mp lt
  rw [offset_next h ha]; omega

/-- Fills pixels `lo … hi - 1` of the columns `c, c + 1, …` from the list. -/
def fillColumns {K n S : Nat} (step : USize) (hK : step.toNat = K) (hS : n * K ≤ S)
    (hz : S + K < USize.size) (hn : 4 * n < USize.size) (lo hi : Nat) (hl : lo ≤ hi) (hh : hi ≤ n) :
    (cs : List ByteColumn) → (∀ p ∈ cs, p.1.data.size = 4 * n) → (c : Nat) → c + cs.length = K →
    { b : ByteArray // b.size = S } → { b : ByteArray // b.size = S }
  | [], _, _, _, out => out
  | (p, ⟨off, maxIn, ident, down, shift, mul, half, den⟩, sh) :: rest, hp, c, hc, out =>
    have hd : p.data.size = 4 * n := hp _ (List.mem_cons_self ..)
    have hc' : c < K := by simp only [List.length_cons] at hc; omega
    have hk : hi * K ≤ n * K := Nat.mul_le_mul_right K hh
    have lk : lo * K ≤ hi * K := Nat.mul_le_mul_right K hl
    have e4 (i : Nat) (h : i ≤ n) : (4 * i).toUSize.toNat = 4 * i :=
      USize.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (by omega) hn)
    have inv : ∃ i, i ≤ hi ∧ (4 * lo).toUSize.toNat = 4 * i ∧ (lo * K + c).toUSize.toNat = i * K + c :=
      ⟨lo, hl, e4 lo (by omega),
        USize.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (by omega : lo * K + c ≤ S + K) hz)⟩
    let out := if ident then
        fillColumn (fun v => columnByte ⟨off, maxIn, true, down, shift, mul, half, den⟩ sh v) p.data
          (4 * hi).toUSize step (hd ▸ hn) (e4 hi hh) (by omega) hK hc' (by omega) hz out
          (4 * lo).toUSize (lo * K + c).toUSize inv
      else
        fillColumn (fun v => columnByte ⟨off, maxIn, false, down, shift, mul, half, den⟩ sh v) p.data
          (4 * hi).toUSize step (hd ▸ hn) (e4 hi hh) (by omega) hK hc' (by omega) hz out
          (4 * lo).toUSize (lo * K + c).toUSize inv
    fillColumns step hK hS hz hn lo hi hl hh rest (fun q hq => hp q (List.mem_cons_of_mem _ hq))
      (c + 1) (by simp only [List.length_cons] at hc; omega) out

/-- Pixels filled per column before moving to the next column. -/
def columnBlock : Nat := 1024

/-- Fills all columns from pixel `lo` on, `columnBlock` pixels at a time. -/
def fillBlocks {K n S : Nat} (step : USize) (hK : step.toNat = K) (hS : n * K ≤ S)
    (hz : S + K < USize.size) (hn : 4 * n < USize.size) (cs : List ByteColumn)
    (hp : ∀ p ∈ cs, p.1.data.size = 4 * n) (hc : 0 + cs.length = K) (lo : Nat)
    (out : { b : ByteArray // b.size = S }) : { b : ByteArray // b.size = S } :=
  if h : lo < n then
    fillBlocks step hK hS hz hn cs hp hc (min n (lo + columnBlock))
      (fillColumns step hK hS hz hn lo (min n (lo + columnBlock)) (by simp only [columnBlock]; omega)
        (Nat.min_le_left ..) cs hp 0 hc out)
  else out
termination_by n - lo
decreasing_by simp only [columnBlock]; omega

/-- The byte columns of the channels, in output order. -/
def byteColumns (wide : Bool) (cs : List (Plane × Scaler)) : List ByteColumn :=
  cs.flatMap fun (p, s) => if wide then [(p, s, 8), (p, s, 0)] else [(p, s, 0)]

/-- The compact interleaving loop from an empty buffer, by columns when the sizes fit. -/
def interleaveCompact (wide : Bool) (cs : List (Plane × Scaler)) (n : Nat) (size : Nat) : ByteArray :=
  let cols := byteColumns wide cs
  if h : (∀ p ∈ cols, p.1.data.size = 4 * n) ∧ size = n * cols.length ∧
      size + cols.length ≤ 4294967295 ∧ 4 * n ≤ 4294967295 then
    (fillBlocks (S := size) cols.length.toUSize
      (USize.toNat_ofNat_of_lt' (addressable (by omega))) (Nat.le_of_eq h.2.1.symm)
      (addressable h.2.2.1) (addressable h.2.2.2) cols h.1 (Nat.zero_add _) 0
      ⟨pushZeros (ByteArray.emptyWithCapacity size) size, by
        rw [size_pushZeros]; exact Nat.zero_add _⟩).1
  else interleaveLoop (fun p s i => s.apply ((p.get? i).getD 0)) wide cs (ByteArray.emptyWithCapacity size) 0 n

/-- `interleave` with the compact planes packed by `interleaveCompact`. -/
def interleaveFast (L : Limits) (width height : Nat) (chs : Array Channel) (wide : Bool)
    (mode : Scaling := .linear) : Except Error ByteArray := do
  for c in chs do
    if c.plane.width != width || c.plane.height != height then
      throw (.malformed Image.loc "channel size differs from the image size")
  let n := width * height
  let size := n * chs.size * (if wide then 2 else 1)
  L.check Image.loc .decodedBytes size
  let t := if wide then 16 else 8
  let cs := chs.toList.map fun c => (c.plane, Scaler.make mode c.depth c.signed t)
  if h : cs.all (fun c => c.1.compact?.isSome) then
    let planes := cs.attach.map fun ⟨c, hc⟩ => (c.1.compact?.get (List.all_eq_true.mp h c hc), c.2)
    return interleaveCompact wide planes n size
  return interleaveLoop (fun p s i => s.applyNative ((p.get? i).getD 0)) wide cs
    (ByteArray.emptyWithCapacity size) 0 n

/-! The proof reads both buffers byte by byte: byte `t` of the output is column `t % K` of pixel
`t / K`. -/

/-- The byte a column holds for pixel `i`. -/
private def byteAt (i : Nat) (c : ByteColumn) : UInt8 := columnByte c.2.1 c.2.2 ((c.1.get? i).getD 0)

/-- Byte `r` of pixel `i`. -/
private def pixelByte (cs : List ByteColumn) (r i : Nat) : UInt8 := (cs[r]?.map (byteAt i)).getD 0

private theorem ite_yes {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp only [h, ↓reduceIte]

private theorem ite_no {α : Type} {c : Prop} [Decidable c] (h : ¬c) (a b : α) :
    (if c then a else b) = b := by simp only [h, ↓reduceIte]

/-- Byte position to column and pixel. -/
private theorem position {K c : Nat} (hc : c < K) (i : Nat) :
    (i * K + c) / K = i ∧ (i * K + c) % K = c := by
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hc,
    Nat.mod_eq_of_lt hc]
  exact ⟨rfl, rfl⟩

private theorem getD_set (a : Array UInt8) (j t : Nat) (v : UInt8) (hj : j < a.size) :
    (a.set j v hj).getD t 0 = if j = t then v else a.getD t 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_set]
  split <;> rfl

private theorem getD_uset (a : ByteArray) (j : USize) (t : Nat) (v : UInt8) (hj : j.toNat < a.size) :
    (a.uset j v hj).data.getD t 0 = if j.toNat = t then v else a.data.getD t 0 :=
  getD_set a.data j.toNat t v hj

/-- The bytes `fillColumn` writes. -/
private theorem fillColumn_get (g : Int32 → UInt8) {K c m S : Nat} (p : Plane) (e step : USize)
    (ha : p.data.size < USize.size) (he : e.toNat = 4 * m) (hm : 4 * m ≤ p.data.size)
    (hK : step.toNat = K) (hc : c < K) (hS : m * K ≤ S) (hz : S + K < USize.size) (t : Nat) :
    ∀ (k i : Nat) (out : { b : ByteArray // b.size = S }) (o j : USize)
      (inv : ∃ i, i ≤ m ∧ o.toNat = 4 * i ∧ j.toNat = i * K + c), i + k = m → o.toNat = 4 * i →
      j.toNat = i * K + c →
      (fillColumn g p.data e step ha he hm hK hc hS hz out o j inv).1.data.getD t 0 =
        if (i ≤ t / K ∧ t / K < m) ∧ t % K = c then g ((p.get? (t / K)).getD 0)
        else out.1.data.getD t 0
  | 0, i, out, o, j, inv, hi, ho, hj => by
    have lt : ¬ o < e := fun c => by have := USize.lt_iff_toNat_lt.mp c; omega
    unfold fillColumn
    simp only [lt, ↓reduceDIte]
    rw [ite_no (by omega)]
  | k + 1, i, out, o, j, inv, hi, ho, hj => by
    have lt : o < e := USize.lt_iff_toNat_lt.mpr (by omega)
    have h : o.toNat + 4 ≤ p.data.size := by omega
    have hp := p.size_eq
    have hi' : i < p.width * p.height := by omega
    have h3 : (i + 1) * K ≤ m * K := Nat.mul_le_mul_right K (by omega)
    have h4 : (i + 1) * K = i * K + K := Nat.succ_mul ..
    unfold fillColumn
    simp only [lt, ↓reduceDIte]
    rw [fillColumn_get g p e step ha he hm hK hc hS hz t k (i + 1) _ _ _ _ (by omega)
      (by rw [offset_next h ha]; omega) (by rw [offset_add (n := S + K) (by omega) hz]; omega)]
    dsimp only
    rw [getD_uset, load_eq_get p i hi' o ho h ha, hj]
    obtain ⟨q1, q2⟩ := position hc i
    by_cases h5 : i * K + c = t
    · subst h5
      rw [q1, q2, ite_no (by omega), ite_yes rfl, ite_yes (by omega)]
      simp only [Plane.get?, hi', ↓reduceDIte, Option.getD_some]
    · have h6 : ¬ (t / K = i ∧ t % K = c) := fun ⟨a, b⟩ => h5 (by
        rw [← a, ← b, Nat.mul_comm]; exact Nat.div_add_mod t K)
      rw [ite_no h5]
      by_cases h7 : (i + 1 ≤ t / K ∧ t / K < m) ∧ t % K = c
      · rw [ite_yes h7, ite_yes (by omega)]
      · rw [ite_no h7, ite_no (by omega)]

/-- The bytes `fillColumns` writes. -/
private theorem fillColumns_get {K n S : Nat} (step : USize) (hK : step.toNat = K) (hS : n * K ≤ S)
    (hz : S + K < USize.size) (hn : 4 * n < USize.size) (lo hi : Nat) (hl : lo ≤ hi) (hh : hi ≤ n)
    (t : Nat) : ∀ (cs : List ByteColumn) (hp : ∀ p ∈ cs, p.1.data.size = 4 * n) (c : Nat)
      (hc : c + cs.length = K) (out : { b : ByteArray // b.size = S }) (_pos : 0 < K),
      (fillColumns step hK hS hz hn lo hi hl hh cs hp c hc out).1.data.getD t 0 =
        if (lo ≤ t / K ∧ t / K < hi) ∧ c ≤ t % K then pixelByte cs (t % K - c) (t / K)
        else out.1.data.getD t 0
  | [], hp, c, hc, out, pos => by
    have := Nat.mod_lt t pos
    simp only [List.length_nil] at hc
    simp only [fillColumns]
    rw [ite_no (by omega)]
  | (p, s, sh) :: rest, hp, c, hc, out, pos => by
    have hd : p.data.size = 4 * n := hp _ (List.mem_cons_self ..)
    have hc' : c < K := by simp only [List.length_cons] at hc; omega
    have hk : hi * K ≤ n * K := Nat.mul_le_mul_right K hh
    have lk : lo * K ≤ hi * K := Nat.mul_le_mul_right K hl
    have e4 (i : Nat) (h : i ≤ n) : (4 * i).toUSize.toNat = 4 * i :=
      USize.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (by omega) hn)
    have ej : (lo * K + c).toUSize.toNat = lo * K + c :=
      USize.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (by omega : lo * K + c ≤ S + K) hz)
    have key : ∀ out' : { b : ByteArray // b.size = S },
        out'.1.data.getD t 0 = (if (lo ≤ t / K ∧ t / K < hi) ∧ t % K = c then byteAt (t / K) (p, s, sh)
          else out.1.data.getD t 0) →
        (fillColumns step hK hS hz hn lo hi hl hh rest (fun q hq => hp q (List.mem_cons_of_mem _ hq))
          (c + 1) (by simp only [List.length_cons] at hc; omega) out').1.data.getD t 0 =
        if (lo ≤ t / K ∧ t / K < hi) ∧ c ≤ t % K then pixelByte ((p, s, sh) :: rest) (t % K - c) (t / K)
        else out.1.data.getD t 0 := by
      intro out' e
      rw [fillColumns_get step hK hS hz hn lo hi hl hh t rest _ _ _ out' pos, e]
      by_cases a : lo ≤ t / K ∧ t / K < hi
      · by_cases b : c + 1 ≤ t % K
        · rw [ite_yes ⟨a, b⟩, ite_yes ⟨a, by omega⟩, show t % K - c = t % K - (c + 1) + 1 by omega]
          simp only [pixelByte, List.getElem?_cons_succ]
        · rw [ite_no (fun x => b x.2)]
          by_cases b' : t % K = c
          · rw [ite_yes ⟨a, b'⟩, ite_yes ⟨a, by omega⟩, b', Nat.sub_self]
            simp only [pixelByte, List.getElem?_cons_zero, Option.map_some, Option.getD_some]
          · rw [ite_no (fun x => b' x.2), ite_no (by omega)]
      · rw [ite_no (fun x => a x.1), ite_no (fun x => a x.1), ite_no (fun x => a x.1)]
    obtain ⟨off, maxIn, ident, down, shift, mul, half, den⟩ := s
    cases ident
    · exact key _ (fillColumn_get _ p _ step _ _ _ hK hc' _ hz t (hi - lo) lo out _ _ _ (by omega)
        (e4 lo (by omega)) ej)
    · exact key _ (fillColumn_get _ p _ step _ _ _ hK hc' _ hz t (hi - lo) lo out _ _ _ (by omega)
        (e4 lo (by omega)) ej)

/-- The bytes `fillBlocks` writes. -/
private theorem fillBlocks_get {K n S : Nat} (step : USize) (hK : step.toNat = K) (hS : n * K ≤ S)
    (hz : S + K < USize.size) (hn : 4 * n < USize.size) (cs : List ByteColumn)
    (hp : ∀ p ∈ cs, p.1.data.size = 4 * n) (hc : 0 + cs.length = K) (pos : 0 < K) (t lo : Nat)
    (out : { b : ByteArray // b.size = S }) :
    (fillBlocks step hK hS hz hn cs hp hc lo out).1.data.getD t 0 =
      if lo ≤ t / K ∧ t / K < n then pixelByte cs (t % K) (t / K) else out.1.data.getD t 0 := by
  unfold fillBlocks
  split
  · rw [fillBlocks_get step hK hS hz hn cs hp hc pos t (min n (lo + columnBlock)), fillColumns_get
      (_pos := pos), Nat.sub_zero]
    simp only [Nat.zero_le, and_true]
    by_cases a : min n (lo + columnBlock) ≤ t / K ∧ t / K < n
    · rw [ite_yes a, ite_yes (by omega)]
    · rw [ite_no a]
      by_cases b : lo ≤ t / K ∧ t / K < min n (lo + columnBlock)
      · rw [ite_yes b, ite_yes (by omega)]
      · rw [ite_no b, ite_no (by omega)]
  · rw [ite_no (by omega)]
termination_by n - lo
decreasing_by simp only [columnBlock]; omega

private theorem pushPixel_columns (wide : Bool) (i : Nat) : ∀ (cs : List (Plane × Scaler)) (out : ByteArray),
    pushPixel (fun p s i => s.apply ((p.get? i).getD 0)) wide i out cs =
      (byteColumns wide cs).foldl (fun b c => b.push (byteAt i c)) out
  | [], _ => rfl
  | (p, s) :: rest, out => by
    have h0 (u : UInt64) : u >>> 0 = u := by
      apply UInt64.toNat_inj.mp; simp
    simp only [pushPixel, byteColumns, List.flatMap_cons, List.foldl_append]
    rw [pushPixel_columns wide i rest]
    cases wide <;>
      simp only [↓reduceIte, Bool.false_eq_true, List.foldl_cons, List.foldl_nil, byteAt, columnByte,
        h0, byteColumns]

private theorem getD_push (a : ByteArray) (v : UInt8) (t : Nat) :
    (a.push v).data.getD t 0 = if t = a.size then v else a.data.getD t 0 := by
  change (a.data.push v).getD t 0 = _
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  change (if t = a.size then some v else a.data[t]?).getD 0 = _
  split <;> rfl

private theorem push_get (i t : Nat) : ∀ (cs : List ByteColumn) (out : ByteArray),
    (cs.foldl (fun b c => b.push (byteAt i c)) out).size = out.size + cs.length ∧
    (cs.foldl (fun b c => b.push (byteAt i c)) out).data.getD t 0 =
      if out.size ≤ t ∧ t < out.size + cs.length then pixelByte cs (t - out.size) i
      else out.data.getD t 0
  | [], out => ⟨rfl, by simp only [List.foldl_nil, List.length_nil]; rw [ite_no (by omega)]⟩
  | c :: rest, out => by
    obtain ⟨h1, h2⟩ := push_get i t rest (out.push (byteAt i c))
    simp only [List.foldl_cons, List.length_cons]
    rw [h1, h2, getD_push, ByteArray.size_push]
    refine ⟨by omega, ?_⟩
    by_cases a : t = out.size
    · subst a
      rw [ite_no (by omega), ite_yes rfl, ite_yes (by omega), Nat.sub_self]
      simp only [pixelByte, List.getElem?_cons_zero, Option.map_some, Option.getD_some]
    · by_cases b : out.size + 1 ≤ t ∧ t < out.size + 1 + rest.length
      · rw [ite_yes b, ite_yes (by omega), show t - out.size = t - (out.size + 1) + 1 by omega]
        simp only [pixelByte, List.getElem?_cons_succ]
      · rw [ite_no b, ite_no a, ite_no (by omega)]

private theorem interleaveLoop_get (wide : Bool) (cs : List (Plane × Scaler)) (t : Nat) :
    ∀ (k i : Nat) (out : ByteArray), out.size = i * (byteColumns wide cs).length →
    let q := interleaveLoop (fun p s i => s.apply ((p.get? i).getD 0)) wide cs out i k
    q.size = (i + k) * (byteColumns wide cs).length ∧
    (t < q.size → q.data.getD t 0 = if i ≤ t / (byteColumns wide cs).length then
      pixelByte (byteColumns wide cs) (t % (byteColumns wide cs).length) (t / (byteColumns wide cs).length)
      else out.data.getD t 0)
  | 0, i, out, hs => by
    simp only [interleaveLoop, Nat.add_zero]
    refine ⟨hs, fun ht => ?_⟩
    rw [ite_no]
    have := Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ hs ▸ ht :
      t < (byteColumns wide cs).length * i)
    omega
  | k + 1, i, out, hs => by
    simp only [interleaveLoop]
    rw [pushPixel_columns]
    obtain ⟨p1, p2⟩ := push_get i t (byteColumns wide cs) out
    generalize (byteColumns wide cs).foldl (fun b c => b.push (byteAt i c)) out = next at p1 p2
    obtain ⟨q1, q2⟩ := interleaveLoop_get wide cs t k (i + 1) next (by rw [p1, hs, Nat.succ_mul])
    generalize (byteColumns wide cs) = cols at *
    refine ⟨by rw [q1]; congr 1; omega, fun ht => ?_⟩
    rw [q2 ht, p2, hs]
    have pos : 0 < cols.length := by
      rcases Nat.eq_zero_or_pos cols.length with z | z
      · rw [q1, z, Nat.mul_zero] at ht; omega
      · exact z
    have dm := Nat.div_add_mod t cols.length
    have ml := Nat.mod_lt t pos
    rw [Nat.mul_comm] at dm
    by_cases a : i + 1 ≤ t / cols.length
    · rw [ite_yes a, ite_yes (by omega)]
    · rw [ite_no a]
      by_cases b : t / cols.length = i
      · rw [b] at dm ⊢
        rw [ite_yes (by omega), ite_yes (Nat.le_refl _), show t - i * cols.length = t % cols.length by omega]
      · have : (t / cols.length + 1) * cols.length ≤ i * cols.length :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at this
        rw [ite_no (by omega), ite_no (by omega)]

/-- `interleaveCompact` computes the push loop from an empty buffer. -/
theorem interleaveCompact_eq (wide : Bool) (cs : List (Plane × Scaler)) (n size : Nat) :
    interleaveCompact wide cs n size =
      interleaveLoop (fun p s i => s.apply ((p.get? i).getD 0)) wide cs
        (ByteArray.emptyWithCapacity size) 0 n := by
  unfold interleaveCompact
  simp only
  split
  · rename_i h
    have hs := (interleaveLoop_get wide cs 0 n 0 (ByteArray.emptyWithCapacity size)
      (Nat.zero_mul _).symm).1
    rw [Nat.zero_add] at hs
    refine ByteArray.ext (Array.ext ?_ fun t h1 h2 => ?_)
    · exact Eq.trans (Subtype.property (p := fun b : ByteArray => b.size = size) _) (h.2.1.trans hs.symm)
    · have get := (interleaveLoop_get wide cs t n 0 (ByteArray.emptyWithCapacity size)
        (Nat.zero_mul _).symm).2 h2
      have ht : t < n * (byteColumns wide cs).length := hs ▸ h2
      have pos : 0 < (byteColumns wide cs).length := by
        rcases Nat.eq_zero_or_pos (byteColumns wide cs).length with z | z
        · rw [z, Nat.mul_zero] at ht; omega
        · exact z
      have at_get (a : Array UInt8) (h : t < a.size) : a[t] = a.getD t 0 := by
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h, Option.getD_some]
      rw [at_get _ h1, at_get _ h2, get, fillBlocks_get (pos := pos), ite_yes (Nat.zero_le _),
        ite_yes ⟨Nat.zero_le _, Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ ht)⟩]
  · rfl

/-- The compiled `interleaved8` and `interleaved16` pack through `interleaveFast`; every
statement about `interleave` applies unchanged. -/
@[csimp] theorem interleave_eq_fast : @interleave = @interleaveFast := by
  funext L width height chs wide mode
  unfold interleave interleaveFast
  simp only [interleaveCompact_eq]

namespace Image

/-- The channels interleaved: colours, then (with `withAlpha`) the opacity channel. -/
def outChannels (img : Image) (withAlpha : Bool) : Array Channel :=
  match withAlpha, img.alpha with
  | true, some a => img.channels.push a
  | _, _ => img.channels

/-- The image as interleaved 8-bit samples (colours, then alpha with `withAlpha`), scaled
for display (see the module doc). -/
def interleaved8 (img : Image) (L : Limits) (withAlpha : Bool := false)
    (mode : Scaling := .linear) : Except Error ByteArray :=
  interleave L img.width img.height (img.outChannels withAlpha) false mode

/-- The image as interleaved 16-bit big-endian samples (colours, then alpha with
`withAlpha`), scaled for display (see the module doc). -/
def interleaved16 (img : Image) (L : Limits) (withAlpha : Bool := false)
    (mode : Scaling := .linear) : Except Error ByteArray :=
  interleave L img.width img.height (img.outChannels withAlpha) true mode

/-- The soft mask a PDF `/SMaskInData` value selects (ISO 32000-2 §7.4.9): for 1 and 2 the
opacity channel (premultiplied for 2, or when `cdef` says so); `none` for 0, other values,
or an image without an opacity channel. -/
def smaskInData (img : Image) (mode : Nat) : Option SoftMask :=
  if mode == 1 || mode == 2 then
    img.alpha.map fun a => { channel := a, premultiplied := mode == 2 || img.premultiplied }
  else none

end Image

end JPEG2000
