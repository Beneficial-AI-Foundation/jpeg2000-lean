# Accepted deviations from T.800

This file lists the malformed inputs for which a decoder entry point returns an image. Task 9.3
adds the lenient mode (Plan.md §4 S5, §12).

* `JPEG2000.decodeCodestream` is the strict mode. Task 9.3 does not change it.
* `JPEG2000.decodeCodestreamLenient` (`JPEG2000/Lenient.lean`) returns an image and a report of
  the damaged regions, each with the error that strict decoding raises for it.
* `JPEG2000.decode` and `JPEG2000.decodeLenient` (`JPEG2000/LenientImage.lean`, task 9.3b) are the
  strict and the lenient display decoder for JP2 files and raw codestreams. Both run the same
  colour stages (`Image.display`) on the decoded planes. The lenient one returns the display image
  and the report of `decodeCodestreamLenient`.

## What lenient mode accepts

Each row is a violation that strict mode rejects. Lenient mode treats the data of the region as
missing, and missing coefficients are zero.

| Violation | Clause | Reported region | Result |
|---|---|---|---|
| The `jp2c` box is longer than the file | I.5.4 | `container` | The codestream ends with the file |
| A tile-part is longer than the data, or has `Psot = 0` and no `EOC` follows | A.4.2 | `tilePart` | Its available bytes are used |
| Any other error in a tile-part whose `Psot` stays inside the data: index, part number, marker segments of its header | A.4.2, A.6 | `tilePart` | The tile-part is skipped |
| Something else than `SOT` or `EOC` after a tile-part, or no `EOC` | A.4 | `codestream` | The codestream ends there |
| Wrong number of tile-parts, wrong `Zppt` or `Zplt` sequence | A.4.2, A.7.3, A.7.5 | `tile` | `PLT` data is dropped. The tile is missing if its `PPT` data is unusable |
| Invalid coding parameters after merging a tile's header with the main header | A.6 | `tile` | The tile is missing |
| More `PPM` chunks than tile-parts | A.7.4 | `codestream` | The first chunks are used |
| The packed packet headers of a tile cannot be assembled | A.7.4, A.7.5 | `tile` | The tile is missing |
| A packet header or body is invalid or truncated | B.9, B.10 | `packets` (first lost packet) | The earlier packets of the tile are used |
| A code-block fails the checks before Tier-1 decoding: byte range, size, bit-planes, passes, segments | B.10.7, D.4–D.6 | `codeBlock` | The block is zero |

A missing tile decodes from zero coefficients, so it is mid-grey for unsigned components.

## What stays an error

* The main header, the JP2 boxes before the codestream, and the arguments, for example more
  discarded resolution levels than a tile-component has.
* Every error of the display stages in `decodeLenient`: colour specification, palette, component
  mapping, channel definitions, sYCC conversion. There is no recovery point after the codestream.
  Damage in the codestream does not change these stages, because the planes keep the sizes and formats
  of the header.
* Every `Limits` violation. Both recovery points rethrow it, and `decodeLenient` refuses an excess
  of up-sampled cells or output bytes from the channel shapes, like `decode`.
* With `PPM`, invalid merged parameters of a tile. The packet headers belong to tile-parts by
  position, so no tile can be left out. For the same reason a broken tile-part ends the
  codestream instead of being skipped.

## Limits of the report

* **Corrupt bytes inside a code-block are not detected.** The MQ and raw decoders accept every
  byte sequence. Strict mode also accepts a wrong segmentation symbol (D.5), and a
  report for it would break "strict success gives an empty report". Such a block decodes to wrong
  coefficients in both modes, without a report.
* We know no stream that causes a `codeBlock` entry. The packet decoder checks byte ranges
  and builds the segments itself, and surplus passes are dropped (task 5.8). The check covers the
  errors that the strict Tier-1 interface can return. The test calls it on a modified packet store.
* A wrong `Psot` that stays inside the data can point into the middle of another tile-part. What
  follows is then lost, and the report says `codestream`.
* The report lists at most 1024 regions and counts all of them.

## What is proved

For every input (`Spec/Lenient.lean`, `Spec/LenientLocal.lean`, `Spec/LenientImage.lean`,
`Spec/LenientWork.lean`, `Spec/LenientMarkers.lean`):

| Theorem | Statement |
|---|---|
| `lenient_of_strict` | Strict success gives the same image and an empty report |
| `strict_of_clean` | An empty report means that strict decoding returns the same image |
| `damaged_of_strict_error` | If strict decoding fails, a lenient image has a non-empty report |
| `lenient_limit` | If strict decoding exceeds a limit, lenient decoding fails |
| `lenient_local` | Each sample in a tile's rectangle is the sample of that tile's own reconstruction, made from the packets read for this tile |
| `undamaged_tile` | A tile without damage has the strict reconstruction of its packets |
| `lenient_output` | The output has the grids and formats of the header, within `maxWorkSamples` and `maxDecodedBytes` |
| `report_bounded` | The report lists at most `maxRegions` regions |
| `decodeLenient_of_strict` | If `decode` succeeds, `decodeLenient` gives the same display image and an empty report |
| `decode_of_clean` | An empty report means that `decode` returns the same display image |
| `decodeLenient_damaged` | If `decode` fails, a lenient display image has a non-empty report |
| `decodeLenient_display_error` | If the codestream decodes strictly, an error of `decode` is the error of `decodeLenient` |
| `decodeLenient_limit` | If `decode` exceeds a limit, `decodeLenient` fails |
| `decodeLenient_output` | The display image and its planes stay within the limits, as for `decode` |
| `parseHeader_within` | The header that lenient decoding uses is within the limits of strict parsing |
| `parseHeader_markers` | That header has at most `maxMarkerSegments` markers; skipped tile-parts count too |
| `lenient_work` | An image has at most `maxTiles` tiles. Each tile whose packets were read passed the check against `maxPackets`, and all tiles together have at most `maxCodingPasses` coding passes |

`lenient_work` is about decodes that return an image. The step counts of `Spec/Resources` for the
packet loop, Tier-1 and reconstruction assume a header from the strict parser. They are not yet
proved for a lenient header, nor for lenient decodes that end with an error.
