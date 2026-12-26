import JPEG2000.Image
import JPEG2000.Lenient

/-!
# `JPEG2000.decodeLenient`: the consumer API for damaged files
(Plan.md §4 theorem S5, §12 "Strict and lenient modes"; T.800 Annex I)

Task 9.3b. `decodeLenient` is `decode` with `decodeCodestreamLenient` in place of
`decodeCodestream`. The display stages (`Image.display`: palette, colour conversion, up-sampling,
channel layout) are the strict ones, including the refusal from channel shapes before any channel
is built.

There is no recovery point after the codestream. An error in the JP2 header boxes, the palette,
the channel definitions or the colour conversion is the error of strict decoding, and so is
every limit violation. The only damage in the box structure that is tolerated is a `jp2c` box
that runs past the end of the file (`Lenient.locate`). `Lenient.clampBox` changes no other box and
no offset, so the palette and ICC ranges found then are valid in the original input.

`Spec/LenientImage.lean` proves that this mode is conservative over `decode`.
-/

namespace JPEG2000

/-- The result of a lenient display decode. -/
structure LenientDisplay where
  /-- The display image, with the damaged regions decoded as missing data. -/
  image : Image
  /-- The damaged regions. `damage.clean` says that there are none. -/
  damage : Lenient.Report

/-- **Lenient decoding for display** of a JP2 file or a raw codestream (Plan.md §4 S5). It accepts
everything `decode` accepts, with the same image. Where a tile-part, packet or code-block is
corrupt it goes on without that data and says so in `damage`. Errors in the main header, the JP2
boxes and the colour stages, and all limit violations, remain errors. -/
def decodeLenient (L : Limits) (data : ByteArray) (opts : DecodeOptions := {}) :
    Except Error LenientDisplay := do
  let out ← decodeCodestreamLenient L data opts.reduce
  let image ← Image.display L data opts out.image
  return { image, damage := out.damage }

end JPEG2000
