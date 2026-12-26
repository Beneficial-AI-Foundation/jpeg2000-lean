# Adversarial streams (task 9.2)

`Tests/Adversarial.lean` (suite `adversarial` of `lake exe tests`) holds one or more crafted
inputs for every class of malformed input that has a CVE history in OpenJPEG or JasPer
(Plan.md §8.7). It is a regression suite for **this** decoder. It checks the second half of
milestone M9: every CVE-class stream is rejected or bounded.

* **249 streams**, each decoded by `JPEG2000.decode` and rendered by `interleaved8` under
  `Limits.strict` and under the default limits. The suite asserts the exact outcome: the `Error`
  constructor, its stage and the check that fired (or the `LimitKind` and its bound), or success
  with the exact size and channel count. Where a lie must be harmless, the pixels are also
  compared with those of the honest stream.
* **Truncation**: every proper prefix of a codestream with 11 kinds of marker segment and two
  tile-parts, and of a palette JP2 file, is rejected. At each marker or box boundary the
  constructor is asserted.
* **Time**: each decode must end within 10 s, a generous bound that catches unbounded work.
* **Origin**: all streams are built in Lean from the reference encoder and the marker
  serialisers in `Encode/`. No bytes come from third-party files or published reproducers.

`JPEG2000_ADVERSARIAL_VERBOSE=1 lake exe tests` prints every outcome with its size and time.

## Findings

These inputs were accepted or rejected correctly, but too slowly. A1 (task 9.8), A2 (task 9.9),
A3 (task 9.10), A4 (task 9.13), A5 (task 9.15) and A6 (task 9.16) are fixed, see the table and the
next sections. A7 (tasks 9.17, 9.18 and 9.19) is fixed too. Times are single runs on a shared 8-core arm64 machine; CPU times subtract process start-up.

| Id | Input | Measured | Cause |
|---|---|---|---|
| A1 (fixed) | `POC` entries × many components, default limits | CPU: 1.5 s for 2048 components × 32 entries (8.6 KB), 3.0 s for 2048 × 64, 2.9 s for 4096 × 16. Linear in entries, quadratic in `Csiz`: about 3 CPU hours extrapolated for 16384 × 4096 (about 100 KB), and more with several tiles | `Progression.iterationWork` calls `Volume.re`, hence `Layout.maxLevels` (a pass over all components), for every component of every volume. It runs before the `maxPackets` check it feeds, so that limit does not help. Without `POC` one volume remains: 16384 components take about 6 s (wall time, loaded machine) |
| A2 (fixed) | Code-blocks with 37 bit-planes and no data | Before: 0.5 s for 256 × 256 (146 bytes), 2.1 s for 512 × 512 (338 bytes), 21.6 s for 2048 × 2048 (4178 bytes); about 35 minutes extrapolated at `maxImageArea`. After (task 9.9): 39 ms for 512 × 512, about 0.7 s for 2048 × 2048, about 40 s extrapolated at `maxImageArea` | More than 31 bit-planes selected a wide tier-1 path on boxed coefficients. The compiled path now runs the compact kernels with magnitudes in limbs of 31 planes (`WideSegments.decodeCodeBlockSegs_eq_limbs`), about 2 times the time of a 31-plane block. `maxCodingPasses` still does not weight passes by code-block area |
| A3 (fixed) | `cmap` with 16384 palette channels over 1024 × 1024 | 3.7 s and up to 1 GiB before `limitExceeded workSamples` | `Color.mapSource` checks the running total, so 256 channels were built before the 257th failed. The total is known beforehand and is now checked first |
| A4 (fixed) | 256 tiles × 16384 empty tile-components × 33 resolutions (90 KB, tile-components at the `maxCodeBlocks` bound) | CPU: 264 s; 9.0 s with one resolution | Every stage does constant work per tile, component and resolution: about 76 s in `Header.checkWork`; stack samples put the rest at about 3:1 in `initPrecincts` and `Index.build`. `checkGeometry` bounds tiles × components, not × resolutions, and an empty tile-component adds nothing to the other totals |
| A5 (fixed) | 256 palette channels over a 1024 × 1024 component with `XRsiz` = `YRsiz` = 2 | CPU: about 2.1 s and 1.1 GB before `limitExceeded workSamples` | The palette area is exactly at the limit, so all channels were built before `decode` (`JPEG2000/Image.lean`) computed the up-sampled cells and the output bytes. The compiled `decode` now computes both from the channel shapes first |
| A7 (fixed) | One 9/7 coefficient above 32 bits, for example from seven guard bits | Before: 14.9 s for 4096 × 2048 (131 bytes), 27.5 s for 2048 × 2048 × 3 with ICT (154 bytes), about 590 s extrapolated at `maxWorkSamples`. After: 0.8 s, 1.9 s and about 40 s. With an `RGN` shift of 255: 47 s for 2048 × 2048 × 3, 34 s after task 9.17, under 1 s after task 9.18 | The compact path refuses the component, and every sample then went through arbitrary-precision lifting, colour transform and rounding. Compiled code now uses 64-bit cells up to 2⁵⁶ |

Reproducers: `passes: 1024 full blocks …` (A2); `palette: 16384 mapped channels …` and `palette: 257
mapped channels …` (A3); `palette: 256 mapped channels of 1024x1024, sub-sampled by 2` and the five
cases after it (A5). `Limits.strict` admits at most 4 components
or channels. That excludes the streams of A1, A3 and A4 and bounds A5 to 4 channels. It bounds A2 to
about 0.2 s (2²⁰ samples).

### A7 after task 9.17

Three stages were slow, about 0.6 µs per sample on a changed corpus file and 2.2 µs on an image
without other data: `WideDWT97.synthesize`, `WideICT.colour` and `WideOutput.prepare`. Each now has a
64-bit replacement (`synthesize_eq_fast`, `colour_eq_fast`, `prepare_eq_fast`) that equals the
reference on every input and calls it when the range check fails.

Which coefficients reach the reference? The following is a calculation, not a theorem. Without a
region of interest a dequantised coefficient is below 2⁴⁸, and the synthesis gain over 32 levels is
below 2⁷, so all samples stay below the kernel's limit of 2⁵⁶. An `RGN` shift changes this: a
coefficient may then have up to 292 bit-planes, and one below 2ˢ is not shifted down. A file of about
175 bytes could so reach values near 2²⁵⁰, and these still ran in arbitrary precision until task 9.18.

CPU seconds of `bench --native-pass` with one thread (shared machine, single runs):

| Stream | Bytes | Before | After |
|---|---|---|---|
| `_00042.j2k` with byte 296 set to 223, 1920 × 1080 × 3 | 75301 | 3.8 | 0.34 |
| 4096 × 2048, one coded block, seven guard bits (in the suite) | 131 | 14.9 | 0.8 |
| 2048 × 2048 × 3 with ICT, the same | 154 | 27.5 | 1.9 |
| 2048 × 2048 × 3, `RGN` shift 255, value near 2²⁵⁰ (fixed by task 9.18) | 175 | 47.0 | 34.0 |
| 2048 × 2048 × 3, reversible 5/3 on its wide path (fixed by task 9.19, below) | 138 | 9.4 | 8.8 |

### A7, reversible path, after task 9.19

A 138-byte file with 37 bit-planes (seven guard bits, exponent 31) sends 2048 × 2048 × 3 samples through
the wide 5/3 path. Two stages took nearly all of the time: the lifting (57 %) and the write to the
output (43 %), which evaluated the whole inverse RCT once for each of the three colours. Both now use
64-bit cells: `WideLift53` runs the 5/3 steps in the sweeps of `WideLift`, and `viewsFast` computes the
three colours once per pixel. `wideSource_eq_fast` and `views_eq_fast` prove them equal to the
reference on every input, errors included, so lossless streams stay exact at every precision.

CPU seconds of `bench --native-pass` with one thread (shared machine; ranges are over
alternating runs, the others are single runs):

| Stream | Bytes | Before | After |
|---|---|---|---|
| 2048 × 2048 × 3 with RCT | 138 | 7.0–10.0 | 1.8–2.7 |
| the same without RCT | 138 | 4.8 | 1.1 |
| 4096 × 2048, one component | 110 | 3.0 | 0.7 |
| 4096 × 4096, one component (in the suite) | 110 | 7.7–8.5 | 1.7–2.0 |

Extrapolated to `maxWorkSamples` (2²⁸ samples), the first stream takes about 40 to 60 s instead of 150
to 215 s. Its peak memory fell from 877 MB to 264 MB. What remains is mostly the allocation of one big
integer per sample wherever a stage hands a value above 32 bits to the next one.

Which streams still reach the big integers? This is a calculation, not a theorem. Without a region of
interest a coefficient has at most 37 bit-planes, so it is below 2³⁷. One level adds at most the sum of
the three detail magnitudes and a few units of rounding, so 32 levels give less than 97 · 2³⁷ < 2⁴⁴,
far below the limit of 2⁵⁶. Reaching the limit needs a coefficient above 2⁴⁹, which no accepted
stream has since task 9.18 (`WideQuantBound.parsed_coefficients`).

### A7 after task 9.18

The values near 2²⁵⁰ came from an error in our specification, not from the standard. T.800 (06/2019)
H.1 gives a block `Mb + s` bit-planes. If the first `Mb` bits of a coefficient are zero, step 4
discards its first `s` bits, so a background coefficient keeps only its planes below `Mb`. We kept
the planes from `Mb` to `s − 1` as well. A conforming stream has zeros there, so its samples do not
change.

`Spec.Quant.roiUnshift` now takes `Mb` and discards these planes. Proved:

* `RoiMaxShift.roiUnshift_eq_H1`: the rule equals a literal transcription of H.1 and E-1;
* `Quant.roiUnshift_background`: a background coefficient below 2^Mb is unchanged, and
  `roiUnshift_background_of_le`: with `s ≤ Mb` every one is;
* `WideQuantBound.parsed_coefficients`: for every accepted header, with any shift, every wide
  coefficient is at most 2⁴⁷ in magnitude;
* `WideQuantBound.parsed_pack`: so the 64-bit 9/7 kernel accepts every coefficient plane.

That the later levels, the ICT and the rounding also stay inside their 64-bit ranges is still the
calculation above (2⁴⁷ times a gain below 2⁷ is below 2⁵⁶), not a theorem. If a check failed, the
decoder would use the reference code and give the same result, only slower.

The 175-byte stream of the table takes 0.6 to 0.9 CPU seconds with one thread, against 15.3 to 17.5
before (three interleaved runs; the machine was less loaded than for the table). By extrapolation
that is about 13 to 19 s at `maxWorkSamples`. It is in the suite with a bound of 6 s.

### A3 after task 9.10

`Color.applyMapping` sums the areas of all palette channels (`Color.paletteArea`) and checks the
total against `maxWorkSamples` before it builds a format, a lookup column or a channel. The error is
the same `limitExceeded workSamples`, now with the exact total instead of the first running total
over the limit. `applyMapping_ok_iff` proves that the same mappings are accepted with the same
channels; `applyMapping_refused` and `MappingPrefix.refused_palette_work` prove the exact error and
that a refusal costs only the scan of the sources.

CPU seconds and peak memory of `image-dump` (process start-up included, `LEAN_NUM_THREADS=1`, three
interleaved runs on a shared machine), 1024 × 1024 index component:

| Palette channels | Outcome | Before | After |
|---|---|---|---|
| 16384 | limit `workSamples` | 2.0–2.2 s, 1121 MB | 0.03–0.04 s, 90 MB |
| 257 | limit `workSamples` | 1.9–2.0 s, 1114 MB | 0.03 s, 87 MB |
| 256 | decodes, same output | 3.8–3.9 s, 1116 MB | 3.7–4.7 s, 1116 MB |

### A5 after task 9.15

The compiled `decode` (`decodeFast`) first runs mapping, sYCC conversion and the up-sampling checks on
channel **shapes** (grid size and format, `Image.checkDisplay`): one pass over the channels, no lookup
column and no raster. `Image.checkDisplay_eq` proves that this gives the verdict and the exact error
of the stages that build samples, and `decode_eq_fast` that every result and every error of `decode` is
unchanged. So no input changes its error, and the totals reported are still the exact ones.
`EarlyRefusal.passed` proves that no limit can refuse the image after the shapes have passed. That
covers the up-sampled cells, the output bytes, and the checks of sYCC conversion.

The codestream itself is still decoded first, so a display refusal costs at most that decode.

CPU seconds and peak memory of `image-dump` (process start-up included, `LEAN_NUM_THREADS=1`, three
interleaved runs on a shared machine). Start-up alone is 0.014 s and 63 to 80 MB, depending on how the
binary's pages are cached:

| Input | Outcome | Before | After |
|---|---|---|---|
| A5: 256 channels, 1024 × 1024, sub-sampled by 2 | limit `workSamples` = 2³⁰ | 1.8–1.9 s, 1098 MB | 0.02–0.03 s, 88 MB |
| the same, declared sYCC | limit `workSamples` = 2³⁰ | 1.8–1.9 s, 1111 MB | 0.02–0.03 s, 88 MB |
| 65 channels, sub-sampled by 2 | limit `workSamples` = 65 · 2²² | 0.46–0.47 s, 329 MB | 0.02–0.03 s, 88 MB |
| 256 channels of 38 bits, not sub-sampled | limit `decodedBytes` = 2³¹ | 1.8–1.9 s, 1098 MB | 0.02–0.03 s, 88 MB |
| 4 channels, 512 × 512, sub-sampled by 2 | decodes, same output | 0.09–0.10 s, 87 MB | 0.09 s, 103 MB |

### A4 after task 9.13

`Header.checkResolutions` bounds the tile-component-resolutions of the image, Σ (`NL` + 1) over
tiles and components, by `maxCodeBlocks`; the error is `limitExceeded codeBlocks` with the exact
total. The levels are read from the `COD` and `COC` segments **before** the tiles' parameters are
merged: the merge itself allocates arrays per resolution, so 256 tile `COD`s with 32 levels over a
main header with none (56 KB) reached about 12 GB in the old decoder. Theorems
`tileResolutions_eq` (the count is that of the merged coding) and `parse_resolutions` (every parsed
header is within the bound) are in `Spec/HeaderResolutions.lean`.

This refuses streams that were accepted before. None is in the corpus: all 86 JPEG 2000 files there
(PDF containers not opened) stay within the bound. The largest total is 5400 (`p1_05.j2k`, 225 tiles
× 3 components), 1/776 of the default limit.

| Stream | Bytes | Before | After |
|---|---|---|---|
| 256 tiles × 16384 components × 33 | 52896 | 264 s | refused, 0.02 s |
| the same by tile `COD`s | 56480 | stopped at 39 s, about 12 GB | refused, 0.03 s |

CPU seconds of a serial native decode of the slowest files found that are still accepted (shared
machine, all tile-components empty):

| Stream | Bytes | CPU | Peak memory |
|---|---|---|---|
| 256 tiles × 16384 components × 1, `COD` and `QCD` in each tile | 58016 | 8.3–9.1 s | 923 MB |
| 3000 tiles × 1398 components × 1, `COD` and `QCD` in each tile | 109354 | 8.3–8.6 s | 838 MB |
| 8 tiles × 15887 components × 33 | 48101 | 7.7–7.9 s | 476 MB |

### A6: missing, empty and tiny tiles (found by 9.11, fixed in task 9.16)

A 334-byte file declares 65535 one-sample tiles of 64 components and contains one of them. It decodes
correctly, but took 38 CPU s with one worker thread and 82 CPU s with eight. The limits allow no more
tile-components than this (`maxCodeBlocks`). Three costs had nothing to do with samples:

* **Tasks.** Each tile got a task, and so did three of every four components. Creating and joining
  them was over half of the CPU time. Tiles below 256 samples, or 16 samples per component, now run
  on the calling thread, as do components below 1024 samples (`Parallel.worthTileTask`,
  `Parallel.compTaskSamples`).
* **Powers of two.** Compiled `2 ^ k` allocates GMP integers. It was 74 % of the instructions: a third
  of the total in `Header.checkWork`, the rest in the geometry, the sample range and the DC shift.
  `pow2` shifts one machine word.
* **Header search.** Tier-2 and reconstruction each searched the tile-parts for their tile, which is
  quadratic: 2 s for 65535 tiles. `Decode.tileTable` finds all of them in one pass.

All three are `@[csimp]` replacements proved equal for every input, first errors included
(`tile_eq_par`, `withTiles_eq_par`, `nativeFromHeader_eq_fast`, `pow2_eq`). No limit changed, the same
streams are accepted, and missing tiles still decode to the DC level.

`bench --native-pass`, default limits, single runs on a shared machine. All streams have 8-bit
components, one layer and one resolution unless stated:

| Stream | Bytes | CPU before, 1 / 8 threads | CPU after, 1 / 8 threads |
|---|---|---|---|
| 65535 tiles × 64, one present | 334 | 38 s / 82 s | 1.7 s / 1.5 s |
| 65535 tiles × 64, all present and empty | 5111986 | 90 s / not run | 4.2 s / 4.1 s |
| 65535 tiles × 64, each sample in a block of 16 passes | 17694706 | 122 s / not run | 10.3 s / 10.6 s |
| 65535 tiles × 1, all present and empty | 983092 | 2.8 s / not run | 0.17 s / not run |
| 253 tiles × 16384 components without samples, `COD` and `QCD` in each tile | 57818 | 73 s / not run | 2.8 s / 3.1 s |
| 253 tiles × 16384 components without samples | 52758 | 101 s / not run | 2.5 s / 2.7 s |
| 3000 tiles × 1398, all empty, `COD` and `QCD` in each tile | 4300258 | 48 s / not run | 4.6 s / 5.0 s |
| 8 tiles × 15887 components without samples × 33 resolutions | 48861 | 10.9 s / not run | 1.8 s / 1.7 s |

The A4 table above shows 8 to 9 s for streams like the last four because it was measured with a serial
decoder (`tier1BatchSize` = 1), without tasks.

**What remains.** Up to 4 M tile-components cost about 0.4 µs each when missing, 1 µs when present and
empty, and 2.5 µs with a coded sample. The profile is flat: nearly half of it is allocating and
freeing small objects (rectangles, precinct states, tag trees, planes, blocks). The slowest stream
found needs 18 MB of input, about 0.6 µs per byte. Going further would need flat arrays for the
precinct states of Tier-2 (`initPrecincts`, `PrecState`).

### Lenient decoding after task 9.3d

`decodeCodestreamLenient` and `decodeLenient` had their own copy of the tile loop, from before task
9.16. They also had costs of their own. The slowest were not in damaged files: a **valid** file of
3.7 MB took 29 s, against 0.2 s in strict mode.

* **Copies of the tile array.** The loop over tile-parts kept its state for recovery, so adding a
  tile-part copied the array of all tiles. `partLoopFast` reads the tile-part first and then changes
  the state in place.
* **Tasks and header searches**, as in A6. `tilesFast` uses the same schedule and the same table as the
  strict decoder.
* **Repeated `Zppt`, `Zplt`, `Ztlm` or `Zppm`.** `sortUnique` finds a repeated index only after an
  insertion sort of all segments, which is quadratic, and recovery from a repeated `Zppt` sorted twice.
  `sortUniqueFast` counts the 256 possible values.
* **The check of all code-blocks** (`scan`) built a list of them. `scanStore` does not.

All are `@[csimp]` replacements proved equal for every input, reports and errors included
(`partLoop_eq_fast`, `tiles_eq_fast`, `tile_eq_fast`, `sortUnique_eq_fast`). Joining the reports of the
tiles needed no change: a report lists at most 1024 regions.

CPU seconds of `decodeCodestreamLenient`, default limits, one thread, single runs on a shared machine.
"Strict" is `decodeCodestream` on the same file, or "error" if it rejects it:

| Stream | Bytes | Strict | Lenient before | Lenient after |
|---|---|---|---|---|
| A1: 2400 tiles, 4096 volumes | 67146 | 0.92 | 1.00 | 0.90 |
| A1: 4000 tiles × 1000 empty components | 59160 | 2.0 | 4.7 | 2.3 |
| A2: 1024 blocks of 109 passes | 4178 | 0.47 | 0.49 | 0.50 |
| A4: 253 tiles × 16384 empty components | 52854 | 2.1 | 3.0 | 2.4 |
| A4: 8 tiles × 15887 × 33 resolutions | 47933 | 1.5 | 1.7 | 1.6 |
| A6: 65535 tiles × 64, one present | 334 | 1.4 | 3.7 | 1.4 |
| A6: 65535 tiles × 64, all empty | 5111986 | 3.9 | 19.4 | 4.5 |
| A6: 65535 tiles × 64, all coded | 13500466 | 7.6 | 25.5 | 8.6 |
| A6: 65535 tiles × 1, all empty | 983092 | 0.12 | 9.6 | 0.14 |
| the same with four tile-parts per tile | 3735562 | 0.17 | 28.9 | 0.19 |
| 65535 tiles × 1, no packet in any | 917557 | error | 9.6 | 0.14 |
| 65535 tiles × 64, last packet of each missing | 5046451 | error | 18.8 | 4.9 |
| 65025 tiles of 16 × 16, no packet in any | 910417 | error | 9.2 | 0.6 |
| 65535 tile-parts with a bad header | 1376302 | error | 0.35 | 0.05 |
| 196605 bad tile-parts among 65535 good ones | 3932167 | error | 9.6 | 0.19 |
| 65535 tiles with bad parameters | 1900582 | error | 6.2 | 0.07 |
| 253 tiles × 16384, last component of each bad | 60950 | error | 1.8 | 1.4 |
| `PPM` for 65535 tile-parts, 32767 present | 786510 | error | 4.1 | 0.10 |
| 40000 `PPT` segments with repeated indices | 240081 | error in 1.9 | 3.7 | < 0.01 |
| 400000 `PPT` segments with repeated indices | 2400081 | stopped at 30 | not run | 0.04 |
| 40000 `TLM` segments with repeated indices (an error in both modes) | 240082 | error in 2.5 | 2.5 | < 0.01 |

A5 (palette) is refused by the display stage, which both modes share. No damaged stream found takes
much longer than an accepted one of about the same size: the closest pair is 4.9 s (65535 tiles × 64,
last packets missing) and 4.5 s (the same with all packets).

The strict times of the last three rows are from before task 9.20, which gave the strict parser the
same sort (next section).

The suite `lenient` bounds the time of nine such streams with 40000 tiles (`Tests/Lenient.lean`, `slow`).

### Header and tile-part parsing after task 9.20

The strict parser ran the quadratic sort of the previous section. `sortUniqueFast` and its proof
`sortUnique_eq_fast` now stand before all callers in `TilePart.lean`, so both modes run it. Every
result and every error, with its offset, is the same for every input. CPU seconds of `Header.parse`:

| Repeated indices, 6 bytes a segment | 10000 before | 40000 before | 40000 after | 400000 after | 1600000 after (9.6 MB) |
|---|---|---|---|---|---|
| `Zppt` | 0.11 | 1.86 | < 0.01 | 0.05 | 0.16 |
| `Zplt` | 0.12 | 1.84 | 0.01 | 0.05 | 0.23 |
| `Ztlm` | 0.12 | 2.10 | 0.01 | 0.08 | 0.31 |
| `Zppm` | 0.15 | 2.49 | 0.01 | 0.06 | 0.23 |

The other lists were read for superlinear work, and measured by making each count about four times as
large. None was found in this stage. The table gives, for each kind, the largest stream measured, the
CPU time of `Header.parse` per input megabyte (10⁶ bytes) and the peak memory of the process
(default limits, one thread, single runs on a shared machine):

| Kind | Worst stream measured | Bytes | s per MB | Peak MiB |
|---|---|---|---|---|
| `PPT`, `PLT` | 256 distinct indices in descending order in each of 6400 tile-parts | 9920067 | 0.15 | 248 |
| `PLT` lengths | 14 million lengths of one byte in 255 tile-parts | 14004668 | 0.034 | 357 |
| `TLM`, `PPM` | 1.6 million segments, repeated indices | 9600082 | 0.033 | 280 |
| `PPM` chunks | 240000 empty chunks over 256 segments | 961362 | 0.018 | 14 |
| `PLM` | 2.56 million segments | 12800082 | 0.015 | 233 |
| `COM`, unknown segments | 2.56 million empty unknown segments in a tile-part | 10240082 | 0.017 | 250 |
| Markers without a body | 8 million `0xFF30` in the main header | 16000082 | 0.008 | 327 |
| `COC`, `QCC`, `RGN` | one of each for 16384 components, in a tile | 524366 | 0.026 | 20 |
| `RGN` in every tile | 65535 tiles × 64 components (at `maxCodeBlocks`) | 1376491 | 0.72 | 921 |
| `POC` | 4096 entries in the main header, 65535 tiles | 1011768 | 0.16 | 39 |
| Tile-parts | 1019 tiles × 255 tile-parts, interleaved | 3638916 | 0.038 | 72 |
| Boxes in `jp2h` | 4000 empty boxes | 32152 | 0.05 (2 ms) | 23 |
| Box contents | `bpcc` of 16 million entries | 16000160 | 0.014 | 143 |

* The descending indices cost most of the kinds without a limit: insertion sort of up to 256 segments
  does up to 128 swaps for each. That is linear in the input.
* `RGN` in every tile rebuilds the parameters of all components of the tile. The total is about 1 s,
  because `maxCodeBlocks` bounds the tile-components.
* Boxes are at most `maxBoxes` (4096), and nested superboxes, `res `, `uuid` and later `colr` boxes are
  not read, or only their first bytes.

**Open, outside header parsing.**

* **Tiles × `POC` entries (time).** `maxPackets` bounds the volumes of one tile, not of the image. Fixed
  by task 9.21, next section.
* **Memory.** Header records take 20 to 30 bytes for each input byte in several rows above. At the
  default `maxInputBytes` of 1 GiB that is 20 to 30 GiB (extrapolated). Task 9.23 bounds the records
  per marker, see the next section, and task 9.25 the lengths inside `PLT` segments.
* **`cdef`.** `Color.channelLayout` searches all definitions for each colour. `maxComponents` bounds this
  at 16384 × 16384 steps: 0.15 s for a file of 164 KB.

The suite holds 40000 repeated segments of each of the four kinds with a bound of 1 s.

### Marker segments after task 9.23

`Limits.maxMarkerSegments` bounds the markers of the main header and of all tile-part headers together.
Every marker counts, also `SOC`, `SOT`, `SOD` and those without a body. The parsers check the count
before they look at the next marker, and the lenient parser also counts the headers of tile-parts that
it skips. Peak memory of `Header.parse` without the limit, less the size of the input; the process alone
takes about 28 MiB:

| Record | Input bytes a marker | Memory a marker | Bytes per input byte |
|---|---|---|---|
| marker without a body | 2 | 53 B | 27 |
| unknown segment, `PLM`, empty `COM` | 4 to 6 | 102 to 125 B | 20 to 28 |
| `RGN`, `TLM`, `PPT`, `PLT` with one length | 6 to 8 | 151 to 182 B | 19 to 30 |
| `COC` with 33 precincts | 44 | 1.1 kB | 24 |
| `QCC` with 97 steps | 200 | 2.6 kB | 13 |
| `COM` of 1000 bytes | 1006 | 1.2 kB | 1.2 |
| `PLT` with 65532 lengths of one byte | 65537 | 1.7 to 2.3 MB | 26 to 35 |

* **Default: 2²⁰.** The largest count in the 86 codestreams of the corpus is 778 (`p0_07.j2k`, 257
  tile-parts). 2²⁰ gives each of 65535 tiles 16 markers, that is 14 segments besides `SOT` and `SOD`, or
  4 to each of `maxTileParts` tile-parts. The records then take at most about 190 MB for ordinary small
  segments and 2.7 GB if all are `QCC` with 97 steps, which needs 210 MB of input (extrapolated from
  half as many).
* **`Limits.strict`: 4096.** This is the same ratio, 4 for each tile-part and 16 for each tile.
* **Before and after**, 8 million empty unknown segments in one tile-part (34 MB): 871 MiB and accepted;
  now 133 MiB, of which 32 are the input, and `limitExceeded markerSegments`.

What segments contain is bounded by other limits: `POC` entries by `maxPocEntries`, `TLM` entries and
`PPM` chunks by `maxTileParts`. The bytes of comments are copied once.

The lengths in `PLT` segments count against `maxPackets`, see the next section.

The suite `marker-limit` checks the limit exactly at and one over the count of each stream.

### `PLT` lengths after task 9.25

A length takes one byte of input and about 26 bytes of memory while it is stored. `maxPackets` was checked
only after all tile-parts had been read. The parsers now count the lengths while they read. When the
count passes `maxPackets` they drop the lists read so far and store no more, except for the segment being
read (at most 65532 lengths). They go on counting for every tile and keep `Zplt` of every segment.

* **Strict parsing: nothing changes for any input**, neither results nor errors with their positions and
  numbers (`TilePart.parseTileParts_eq_fast`). There is no early refusal: a broken marker or a repeated
  `Zplt` further on must still be reported as malformed, because lenient decoding goes on after that but
  not after a limit error (`Spec.Lenient.lenient_limit`).
* **Lenient parsing: images, reports and errors are the same.** Decoding never uses the lengths. A tile
  whose tile-parts do not fit together loses its `PLT` data, and its lengths do not count against the
  limit, so 300 full segments with one repeated `Zplt` still decode. What changes is the parsed header in
  the result: if more than `maxPackets` lengths were read, the lengths are missing in all its tiles, also in
  the segments of the tile-parts (`Lenient.tileParts`, `tileParts_eq_fast`).
* **Bound.** `tilePartLoopCap_stored` and `Lenient.partLoopCap_stored`: at most `maxPackets` lengths are
  stored after any number of tile-parts. `headerLoopCap_eq` with `capAcc_stored` says the same inside a
  header.

Peak memory of `Header.parse`, less the size of the input and the 5 MiB of the process, and CPU seconds
(one thread, single runs on a shared machine):

| Stream | Bytes | MiB before | MiB after | CPU s before | CPU s after |
|---|---|---|---|---|---|
| 16.8 million lengths, accepted | 16777554 | 513 | 513 | 0.49 | 0.50 |
| 19.7 million, repeated `Zplt` | 19661182 | 151 | 130 | 0.43 | 0.42 |
| 33.6 million | 33555131 | 801 | 130 | 0.87 | 0.69 |
| 100.3 million | 100271767 | 2685 | 129 | 2.63 | 2.09 |
| 401 million | 401086867 | not run | 129 | not run | 8.40 |

Reading on after the limit costs 0.021 s per MB, so 1 GiB takes about 23 s (extrapolated). The largest
peak is now an accepted stream with `maxPackets` lengths: three lists of them exist while a tile is
assembled.

**The other stores**, peak memory per input byte beyond the input itself:

| Store | Kept as | Large segments | Smallest segments | Capped by |
|---|---|---|---|---|
| `PLM` | byte range of the input | 0.01 | 16 | `maxMarkerSegments` |
| `PPT` | byte range | 0.02 | 26 | `maxMarkerSegments` |
| `PPM` | byte ranges, one list for each chunk | 1.1 (chunks of 60 bytes) | 5.9 (empty chunks) | `maxTileParts`, `maxMarkerSegments` |
| `TLM` | entries | 16 | 28 | `maxTileParts`, `maxMarkerSegments` |
| `COM` | copy of the bytes | 1.3 | 16 | input size; `maxMarkerSegments` |
| unknown segment | byte range | not measured | 24 | `maxMarkerSegments` |

Everything measured above 2 bytes for each input byte is capped by a limit.

### Tiles × `POC` entries after task 9.21

A `POC` list in the main header applies to every tile, and each tile replayed all its volumes. In the
4096-entry stream about 70 % of the instructions were visits of repeated volumes, 25 % the packet budget
and 5 % the volume list and tile set-up. In the RPCL stream with 64 components the visits took 95 %.

All volumes start at layer 0, so the packets that a volume adds depend only on the header:
`ProgressionPlan` lists them for each resolution and component, once for the image. A tile visits only
volumes that send a packet, and gets its budget from one factor per resolution and component.
`Plan.route_work` and `Plan.route_forPackets` prove budget, packets, order and first error equal to the
reference. Strict, parallel and lenient decoding use it. Lists of up to 8 entries run the code of task 9.8.

CPU seconds of `bench --native-pass` (serial, default limits, single runs on a shared machine):

| Stream | Bytes | Before | After |
|---|---|---|---|
| 4096 repeats, 1 component, 4000 tiles | 88743 | 1.70 | 0.01 |
| the same, 65535 tiles | 1011768 | 29.05 | 0.19 |
| 720 RPCL repeats, 64 components, 250 tiles | 24800 | 0.49 | 0.02 |
| the same, 65535 tiles | 5117030 | about 130 (extrapolated) | 5.6 |
| two halves, then 900 overlapping volumes with different bounds and orders, 200 tiles | 22174 | 0.29 | 0.02 |
| 365 volumes, each one layer longer, 4 tiles | 4142 | 0.04 | < 0.01 |
| 350 repeats, 256 precincts of size 1, 20 tiles | 7922 | 0.06 | < 0.01 |
| 1200 volumes over 33 resolutions, 400 tiles | 27367 | 0.12 | 0.01 |
| 4096 entries, 64 components, 1000 tiles with their own `COD` | 120932 | 2.04 | 0.23 |
| 1024 components, 180 repeats, 32 tiles | 37976 | 0.27 | 0.04 |

`POC` in tile-parts is no way around this: `maxPocEntries` counts the entries of the whole codestream.

What is left, in CPU seconds per input megabyte (10⁶ bytes):

* **No plan (4.5).** The plan is built when entries × components × resolutions is at most 2²³ and at most
  2¹⁶ for each tile. Beyond that the tiles run the code of task 9.8: 8192 components and 3063 entries take
  18.6 s for 500 tiles (4.2 MB). `maxCodeBlocks` allows at most 512 such tiles.
* **Another number of layers in every tile (2.7).** A `COD` in the tile-part header changes the budget
  factors, so each tile walks the list once: 14.8 s for 60000 tiles (5.5 MB) with 64 components and 4096
  entries. This is the one case found that still grows with tiles × entries.
* **Tiles without data, lenient mode only.** The new layers are listed before the first packet fails.
  10000 tiles with 64 components and 1400 volumes (150 KB) take 2.3 s, before 1.3 s. The main-header check
  of layers × precincts against `maxPackets` bounds these lists over the image.
* **Memory.** The largest plan measured raises the peak from 37 to 165 MiB (2048 entries, 4096 components).

The suite holds five of these streams with time bounds that the old code misses, and compares the packets
of 120 pseudo-random `POC` lists with the reference.

### A1 after task 9.8

The compiled packet path evaluates each precinct count of a tile once (`Progression.Index`) and skips
what is empty. `iterationWork_eq_idx`, `forPackets_eq_idx` and `decodeTilePacketsWith_eq_idx` prove
the results, limit errors and first errors equal to the reference definitions. Removing the repeated
`maxLevels` alone would not have been enough: the packet iteration had the same fault. Components
without samples in the tile have no packets, so `maxPackets` never charged for scanning them.

CPU seconds of `bench --native-pass` (serial, default limits); `>` marks a run stopped at that time:

| Stream | Bytes | Before | After |
|---|---|---|---|
| 2048 components, 32 `POC` entries | 8562 | 1.40 | 0.01 |
| 16384 components, no `POC` | 65614 | 2.74 | 0.08 |
| 16384 components, 4096 `POC` entries (limit `packets`) | 102482 | > 11 | 0.02 |
| 16384 empty components, 4096 `POC` entries | 86098 | > 57 | 0.05 |
| 16384 empty components, 65535 layers, no `POC` | 49230 | > 59 | 0.04 |
| 4000 tiles, 2048 sent and 2048 repeated volumes | 92746 | > 17 | 2.0 |
| 800 tiles, 100 components, 570 repeated RPCL volumes | 95558 | > 44 | 3.1 |
| 2500 tiles, 20 components, 1280 repeated RPCL volumes | 94088 | > 44 | 4.3 |
| 4000 tiles × 1000 empty components | 59064 | not run | 11.5 |

Of the files of about 100 KB in this table, the slowest that send packets are repeated
volumes over many tiles: `maxPackets` bounds `iterationWork` per tile, not over the image (fixed by task 9.21).

## Classes and public CVE examples

Each CVE number below was looked up in the CVE Program's own records
(`github.com/CVEProject/cvelistV5`) on 2026-12-22, and what is said about it comes from that
record. Records usually name a function, not the malformed field, so assigning a CVE to a class is
our reading. The streams represent the class; they were not derived from, or tested against, the
affected programs. CVEs in encoders, format converters and command-line tools are left out. Where
no record could be tied to a class, the table says so instead of guessing.

| Class | Public CVE examples | Streams |
|---|---|---|
| Huge tile grids, tile index out of range | CVE-2014-8157, CVE-2018-9154 (`jpc_dec_process_sot`); CVE-2019-6988 (excess allocation in `opj_tcd_init_tile`), CVE-2023-39328 (described as similar) | 8 |
| Zero-sized, tiny and very many precincts | none verified that names precincts; the nearest are the position-iterator faults under *Sub-sampling* and *POC* | 6 |
| Overflowing code-block sizes, `COC` for a missing component | CVE-2014-9029 (`jpc_dec_cp_setfromcox`); CVE-2020-6851, CVE-2020-8112 (`opj_t1_clbl_decode_processor`) | 9 |
| Malformed tag trees and packet headers | CVE-2016-1924 (`opj_tgt_reset`); CVE-2017-6852 (`jpc_dec_decodepkt`); CVE-2016-9391 (`jpc_bitstream_getbits`) | 10 |
| Excess coding passes, tier-1 work | CVE-2023-39329 (resource exhaustion in `opj_t1_decode_cblks`); CVE-2017-5503 (`dec_clnpass`) | 9 |
| Truncated tile-parts, `Psot`/`TPsot`/`TNsot` lies | CVE-2014-7945 (out-of-bounds read, `j2k.c`, `jp2.c`, `t2.c`; the record does not name the field) | 18 |
| Progression-order-change loops | CVE-2016-1626 (`opj_pi_update_decode_poc`); CVE-2016-7163 (`opj_pi_create_decode`); CVE-2016-1867, CVE-2016-10251 (`jpc_pi_nextcprl`); CVE-2016-9583 (`jpc_pi_nextpcrl`) | 21 |
| Image, tile and depth overflow in `SIZ` | CVE-2016-5139, CVE-2016-5158 (`opj_tcd_init_tile`); CVE-2016-5152 (`opj_tcd_get_decoded_tile_size`); CVE-2016-5157 (crafted coordinates); CVE-2016-9387 (`jpc_dec_process_siz`); CVE-2016-10249 (`jpc_dec_tiledecode`) | 17 |
| Zero, huge and unequal sub-sampling | CVE-2016-8691 (`XRsiz`), CVE-2016-8692 (`YRsiz`); CVE-2016-10506, CVE-2016-9112 (division by zero in `opj_pi_next_*`); CVE-2016-3183, CVE-2021-3575 (sYCC conversion) | 9 |
| `SIZ` against `ihdr`/`bpcc`/`colr` | CVE-2021-3272 (channels against components, `jp2_decode`); CVE-2014-8137, CVE-2016-1577, CVE-2016-2116 (ICC profile) | 12 |
| `pclr`, `cmap`, `cdef` indices | CVE-2021-3443 (component references); CVE-2021-3467 (`cdef`); CVE-2018-19541 (`jas_image_depalettize`); CVE-2017-6850 (`jp2_cdef_destroy`) | 27 |
| Box length overflow, order, count, nesting | CVE-2016-8887, CVE-2016-10250 (clean-up of box data on error); none verified that names a box length | 18 |
| Packed packet header inconsistencies | CVE-2015-1239 (`j2k_read_ppm_v3`); CVE-2017-13745 (`jpc_ppmstabtostreams`) | 16 |
| `TLM`/`PLT`/`CRG` and segment-length lies | CVE-2011-4517 (`CRG`); none verified for `TLM` or `PLT` | 16 |
| Excess levels and layers, step-size count | CVE-2011-4516 (resolution levels in `COD`); CVE-2016-9560 (`jpc_tsfb_getbands2`); CVE-2016-9392, CVE-2016-9399 (`calcstepsizes`) | 21 |
| Region-of-interest shift extremes | CVE-2017-5504 (`jpc_undo_roi`); CVE-2014-9029 (`jpc_dec_cp_setfromrgn`) | 8 |
| Input that stops at once | CVE-2025-54874 (`opj_jp2_read_header`, stream too short) | 5 |

## Streams and outcomes

The stage is in parentheses. "Same" means the same outcome as under `Limits.strict`.

### Controls

| Stream | Bytes | `Limits.strict` | Default limits |
|---|---|---|---|
| control: grey | 247 | decodes, 16 × 16, 1 ch. | same |
| control: colour | 695 | decodes, 16 × 16, 3 ch. | same |
| control: empty packets | 90 | decodes, 16 × 16, 1 ch. | same |
| control: one block | 84 | decodes, 16 × 16, 1 ch. | same |

### Huge tile grids, tile index out of range

| Stream | Bytes | `Limits.strict` | Default limits |
|---|---|---|---|
| tiles: 1024x1024 image, 1x1 tiles | 82 | limit `tiles` (marker) | same |
| tiles: 2^32-1 square, 1x1 tiles | 82 | limit `imageSide` (marker) | same |
| tiles: 4096 declared, one present | 82 | limit `tiles` (marker) | decodes, 256 × 256, 1 ch. |
| tiles: 65025 tiles x 100 components | 379 | limit `components` (marker) | limit `codeBlocks` (marker) |
| tiles: 16384 one-sample tiles x 64 components, one present | 334 | limit `components` (marker) | decodes, 16384 × 1, 64 ch. |
| tiles: 8192 one-sample tiles x 64 components, all empty | 639232 | limit `components` (marker) | decodes, 8192 × 1, 64 ch. |
| tiles: Isot = number of tiles | 247 | malformed (marker) | same |
| tiles: Isot = 65535 | 247 | malformed (marker) | same |
| tiles: 17 tile-parts of one tile | 471 | limit `tilePartsPerTile` (marker) | decodes, 16 × 16, 1 ch. |
| tiles: first tile outside the image | 247 | malformed (marker) | same |

### Zero-sized, tiny and very many precincts

| Stream | Bytes | `Limits.strict` | Default limits |
|---|---|---|---|
| precincts: exponent 0 above resolution 0 | 154 | malformed (marker) | same |
| precincts: exponent 0 at resolution 0 only | 108 | decodes, 16 × 16, 1 ch. | same |
| precincts: exponent 0, no decomposition | 338 | decodes, 16 × 16, 1 ch. | same |
| precincts: 2^20 one-sample precincts | 90 | limit `codeBlocks` (marker) | truncated (tier2) |
| precincts: 2^24 precincts | 90 | limit `imageArea` (marker) | limit `codeBlocks` (marker) |
| precincts: array shorter than the levels | 91 | truncated (marker) | same |

### Overflowing code-block sizes, `COC` for a missing component

| Stream | Bytes | `Limits.strict` | Default limits |
|---|---|---|---|
| code-blocks: width exponent 11 | 247 | malformed (marker) | same |
| code-blocks: 1024x1024 | 247 | malformed (marker) | same |
| code-blocks: exponent bytes 255 | 247 | malformed (marker) | same |
| code-blocks: 1024x4 (largest width allowed) | 82 | decodes, 2048 × 16, 1 ch. | same |
| code-blocks: 65536 of 4x4 | 82 | limit `codeBlocks` (marker) | decodes, 1024 × 1024, 1 ch. |
| code-blocks: COC with an invalid size | 258 | malformed (marker) | same |
| code-blocks: COC for component Csiz | 258 | malformed (marker) | same |
| code-blocks: high-throughput style bit | 247 | unsupported (marker) | same |
| code-blocks: reserved style bit | 247 | malformed (marker) | same |

### Malformed tag trees and packet headers

| Stream | Bytes | `Limits.strict` | Default limits |
|---|---|---|---|
| tag tree: zero bit-planes run past Mb | 107 | malformed (tier2) | same |
| tag tree: ends inside the zero bit-planes | 82 | truncated (tier2) | same |
| tag tree: three-level tree, runaway root | 107 | malformed (tier2) | same |
| tag tree: header of 0xFF bytes | 145 | malformed (tier2) | same |
| tag tree: header ends in a stuffing position | 82 | truncated (tier2) | same |
| packet: empty tile data | 81 | truncated (tier2) | same |
| packet: Lblock increment 40 | 87 | malformed (tier2) | same |
| packet: 35-bit length field | 91 | malformed (tier2) | same |
| packet: segment length 2^32-1 | 90 | truncated (tier2) | same |
| packet: segment one byte past the data | 84 | truncated (tier2) | same |

### Excess coding passes, tier-1 work

| Stream | Bytes | `Limits.strict` | Default limits |
|---|---|---|---|
| passes: 164 in one block (Mb = 9) | 86 | limit `passesPerCodeBlock` (tier2) | decodes, 16 × 16, 1 ch. |
| passes: one more than 3K-2 | 84 | decodes, 16 × 16, 1 ch. | same |
| passes: no coded bit-plane left | 84 | decodes, 16 × 16, 1 ch. | same |
| passes: 25 passes over a body of 0xFF | 184 | decodes, 16 × 16, 1 ch. | same |
| passes: 16 full blocks of 109 passes, no data | 146 | decodes, 256 × 256, 1 ch. | same |
| passes: 1024 full blocks of 109 passes, no data | 4178 | limit `imageArea` (marker) | decodes, 2048 × 2048, 1 ch. |
| passes: 64 full blocks of 218 passes at 292 planes | 601 | limit `passesPerCodeBlock` (tier2) | decodes, 512 × 512, 1 ch. |
| passes: 4096 blocks of 109 passes | 16466 | limit `codingPasses` (tier2) | decodes, 256 × 256, 1 ch. |
| passes: 9/7 coefficients above 32 bits, 4096x2048 | 131 | limit `imageArea` (marker) | decodes, 4096 × 2048, 1 ch. |
| passes: background bit in plane 250 under RGN shift 255, 2048x2048x3 | 175 | limit `imageArea` (marker) | decodes, 2048 × 2048, 3 ch. |

### Truncated tile-parts, `Psot`/`TPsot`/`TNsot` lies

| Stream | Bytes | `Limits.strict` | Default limits |
|---|---|---|---|
| Psot: 2^32-1 | 247 | truncated (marker) | same |
| Psot: 3 bytes past the end | 247 | truncated (marker) | same |
| Psot: swallows EOC | 247 | truncated (marker) | same |
| Psot: 4 bytes short | 247 | malformed (marker) | same |
| Psot: 13 | 247 | malformed (marker) | same |
| Psot: 12 | 247 | malformed (marker) | same |
| Psot: 1 | 247 | malformed (marker) | same |
| Psot: 0 without EOC | 245 | truncated (marker) | same |
| Psot: 0 with EOC | 247 | decodes, 16 × 16, 1 ch. | same |
| tile-part: data cut in half, Psot adjusted | 167 | truncated (tier2) | same |
| tile-part: SOD missing | 85 | truncated (marker) | same |
| tile-part: Lsot = 11 | 88 | malformed (marker) | same |
| tile-part: TPsot starts at 1 | 247 | malformed (marker) | same |
| tile-part: TPsot > TNsot | 247 | malformed (marker) | same |
| tile-part: TNsot = 3, one present | 247 | malformed (marker) | same |
| tile-part: repeated TPsot 0 | 421 | malformed (marker) | same |
| tile-part: COD in the second tile-part | 275 | malformed (marker) | same |
| tile-part: tile COD with more levels than QCD steps | 261 | malformed (marker) | same |

### Progression-order-change loops

| Stream | Bytes | `Limits.strict` | Default limits |
|---|---|---|---|
| POC: resolution end = start | 258 | malformed (marker) | same |
| POC: resolution end 255 | 258 | malformed (marker) | same |
| POC: layer end 0 | 258 | malformed (marker) | same |
| POC: component start past the end | 258 | malformed (marker) | same |
| POC: component start = Csiz | 258 | malformed (marker) | same |
| POC: ends far past the stream's | 258 | decodes, 16 × 16, 1 ch. | same |
| POC: progression order 5 | 258 | malformed (marker) | same |
| POC: body of 8 bytes | 259 | malformed (marker) | same |
| POC: empty body | 251 | malformed (marker) | same |
| POC: the same volume 32 times | 475 | decodes, 16 × 16, 1 ch. | same |
| POC: the same volume 4096 times | 28923 | limit `pocEntries` (marker) | limit `packets` (tier2) |
| POC: 4097 entries | 28930 | limit `pocEntries` (marker) | same |
| POC: 4097 entries over two segments | 28934 | limit `pocEntries` (marker) | same |
| POC: 32 volumes over 16384 components | 65906 | limit `components` (marker) | decodes, 1 × 1, 16384 ch. |
| POC: 4096 volumes over 16384 components | 102482 | limit `components` (marker) | limit `packets` (tier2) |
| POC: 4096 volumes over 16384 empty components | 86098 | limit `components` (marker) | unsupported (color) |
| POC: 4096 position-driven volumes over 16384 empty components | 86098 | limit `components` (marker) | unsupported (color) |
| POC: none, 65535 layers over 16384 empty components | 49230 | limit `components` (marker) | unsupported (color) |
| POC: 2048 volumes sent, 2048 repeated, 2400 tiles | 67146 | limit `pocEntries` (marker) | decodes, 2400 × 1, 1 ch. |
| POC: 570 repeated position-driven volumes, 100 components, 250 tiles | 32858 | limit `components` (marker) | decodes, 250 × 1, 100 ch. |
| POC: never reaches the last resolution | 258 | decodes, 16 × 16, 1 ch. | same |
| POC: 4096 repeats, 16000 tiles | 268743 | limit `pocEntries` (marker) | decodes, 16000 × 1, 1 ch. |
| POC: 720 repeats in RPCL, 64 components, 1000 tiles | 83300 | limit `components` (marker) | decodes, 1000 × 1, 64 ch. |
| POC: two halves, then 900 overlapping volumes, 1000 tiles | 84574 | limit `components` (marker) | decodes, 1000 × 1, 64 ch. |
| POC: 365 volumes of one more layer each, 200 tiles | 78426 | limit `layers` (marker) | decodes, 200 × 1, 1 ch. |
| POC: 4096 volumes, 1000 tiles with their own COD | 120932 | limit `components` (marker) | decodes, 1000 × 1, 64 ch. |

### Image, tile and depth overflow in `SIZ`

| Stream | Bytes | `Limits.strict` | Default limits |
|---|---|---|---|
| SIZ: zero size | 247 | malformed (marker) | same |
| SIZ: offset = size | 247 | malformed (marker) | same |
| SIZ: tile width 0 | 247 | malformed (marker) | same |
| SIZ: tile height 0 | 247 | malformed (marker) | same |
| SIZ: tile offset past the image offset | 247 | malformed (marker) | same |
| SIZ: 65536x65536 (area 2^32) | 82 | limit `imageSide` (marker) | limit `imageArea` (marker) |
| SIZ: five 8192x8192 components | 98 | limit `components` (marker) | limit `workSamples` (decode) |
| SIZ: 4096x4096 image from one byte | 82 | limit `imageArea` (marker) | decodes, 4096 × 4096, 1 ch. |
| SIZ: tile size 2^32-1 | 247 | decodes, 16 × 16, 1 ch. | same |
| SIZ: coordinates next to 2^32 | 82 | decodes, 16 × 16, 1 ch. | same |
| SIZ: no component | 244 | malformed (marker) | same |
| SIZ: Csiz 16385 | 247 | malformed (marker) | same |
| SIZ: Csiz larger than the segment | 247 | malformed (marker) | same |
| SIZ: 4096 components | 16462 | limit `components` (marker) | decodes, 16 × 16, 4096 ch. |
| SIZ: depth 39 | 247 | malformed (marker) | same |
| SIZ: depth 128, signed | 247 | malformed (marker) | same |
| SIZ: twice | 290 | malformed (marker) | same |

### Zero, huge and unequal sub-sampling

| Stream | Bytes | `Limits.strict` | Default limits |
|---|---|---|---|
| sub-sampling: XRsiz = 0 | 695 | malformed (marker) | same |
| sub-sampling: YRsiz = 0 | 695 | malformed (marker) | same |
| sub-sampling: MCT over unequal grids | 695 | malformed (marker) | same |
| sub-sampling: 255 on every component | 82 | decodes, 16 × 16, 1 ch. | same |
| sub-sampling: 1 and 255 mixed, position progression | 102 | decodes, 300 × 300, 3 ch. | same |
| sub-sampling: a component without samples | 82 | unsupported (color) | same |
| sub-sampling: sYCC 4:2:0, odd size | 175 | decodes, 15 × 13, 3 ch. | same |
| sub-sampling: sYCC 4:2:0, odd offset | 175 | decodes, 15 × 13, 3 ch. | same |
| sub-sampling: sYCC 4:2:0, one luma column | 175 | decodes, 1 × 1, 3 ch. | same |

### `SIZ` against `ihdr`/`bpcc`/`colr`

| Stream | Bytes | `Limits.strict` | Default limits |
|---|---|---|---|
| JP2: ihdr NC = 1, Csiz = 3 | 780 | decodes, 16 × 16, 3 ch. | same |
| JP2: ihdr NC = 4, Csiz = 1 | 332 | decodes, 16 × 16, 1 ch. | same |
| JP2: ihdr NC = 0 | 332 | malformed (box) | same |
| JP2: ihdr NC = 16385 | 332 | limit `components` (box) | same |
| JP2: ihdr size 2^32-1 | 332 | decodes, 16 × 16, 1 ch. | same |
| JP2: ihdr depth 128 | 332 | malformed (box) | same |
| JP2: bpcc with 2 entries for NC = 3 | 790 | malformed (box) | same |
| JP2: sRGB with one component | 332 | decodes, 16 × 16, 1 ch. | same |
| JP2: sYCC with one component | 332 | decodes, 16 × 16, 1 ch. | same |
| JP2: ICC profile of 4 bytes | 332 | decodes, 16 × 16, 1 ch. | same |
| JP2: colr of 2 bytes | 327 | malformed (box) | same |
| JP2: colr without EnumCS | 329 | malformed (box) | same |

### `pclr`, `cmap`, `cdef` indices

| Stream | Bytes | `Limits.strict` | Default limits |
|---|---|---|---|
| palette: indices past the last entry | 372 | decodes, 16 × 16, 3 ch. | same |
| palette: NE = 0 | 366 | malformed (box) | same |
| palette: NE = 1025 | 1389 | malformed (box) | same |
| palette: NE = 1024 | 3438 | limit `paletteEntries` (box) | decodes, 16 × 16, 3 ch. |
| palette: NPC = 0 | 363 | malformed (box) | same |
| palette: entries missing | 1133 | truncated (box) | same |
| palette: cmap without pclr | 352 | malformed (box) | same |
| palette: cmap component 65535 | 364 | malformed (color) | same |
| palette: cmap column = NPC | 364 | malformed (color) | same |
| palette: cmap columns repaired | 372 | decodes, 16 × 16, 3 ch. | same |
| palette: cmap MTYP 2 | 364 | malformed (color) | same |
| palette: cmap of 5 bytes | 365 | malformed (box) | same |
| palette: empty cmap | 360 | malformed (color) | same |
| palette: 16384 mapped channels of 1024x1024 | 65731 | limit `components` (color) | limit `workSamples` (color) |
| palette: 257 mapped channels of 1024x1024, one above the limit | 1223 | limit `components` (color) | limit `workSamples` (color) |
| palette: 4 mapped channels of 1024x1024, at the strict limit | 211 | decodes, 1024 × 1024, 3 ch. | same |
| palette: 256 mapped channels of 1024x1024, sub-sampled by 2 | 1219 | limit `imageArea` (marker) | limit `workSamples` (color) |
| palette: the same, declared sYCC | 1219 | limit `imageArea` (marker) | limit `workSamples` (color) |
| palette: 65 mapped channels, sub-sampled by 2, one above the limit | 455 | limit `imageArea` (marker) | limit `workSamples` (color) |
| palette: 4 mapped channels of 512x512, sub-sampled by 2, at the strict limit | 211 | decodes, 1024 × 1024, 3 ch. | same |
| palette: 256 mapped channels of 38 bits | 1221 | limit `components` (color) | limit `decodedBytes` (color) |
| palette: 4 mapped channels of 16 bits, twice the strict bytes | 207 | limit `decodedBytes` (color) | decodes, 1024 × 1024, 3 ch. |
| cdef: N = 0 | 790 | malformed (box) | same |
| cdef: N = 65535, one entry | 796 | truncated (box) | same |
| cdef: channel 3 of 3 | 808 | malformed (color) | same |
| cdef: association 4 of 3 | 808 | malformed (color) | same |
| cdef: a channel defined twice | 808 | malformed (color) | same |
| cdef: two channels for one colour | 808 | malformed (color) | same |
| cdef: a colour without a channel | 808 | malformed (color) | same |

### Box length overflow, order, count, nesting

| Stream | Bytes | `Limits.strict` | Default limits |
|---|---|---|---|
| boxes: LBox = 7 | 340 | malformed (box) | same |
| boxes: LBox = 2^32-1 | 340 | truncated (box) | same |
| boxes: XLBox = 15 | 348 | malformed (box) | same |
| boxes: XLBox = 2^64-1 | 348 | truncated (box) | same |
| boxes: ihdr longer than jp2h | 317 | truncated (box) | same |
| boxes: ihdr of 13 bytes | 316 | malformed (box) | same |
| boxes: jp2h without ihdr | 310 | malformed (box) | same |
| boxes: jp2c before jp2h | 332 | malformed (box) | same |
| boxes: no jp2c | 77 | malformed (box) | same |
| boxes: jp2h with LBox = 0 swallows jp2c | 332 | malformed (box) | same |
| boxes: jp2c with LBox = 0 | 332 | decodes, 16 × 16, 1 ch. | same |
| boxes: jp2c cuts the codestream | 330 | truncated (marker) | same |
| boxes: jp2c of 0 bytes | 85 | truncated (marker) | same |
| boxes: 100 free boxes | 1132 | limit `boxes` (box) | decodes, 16 × 16, 1 ch. |
| boxes: 5000 boxes inside jp2h | 40317 | limit `boxes` (box) | same |
| boxes: 1000 nested jp2h | 8317 | decodes, 16 × 16, 1 ch. | same |
| boxes: ftyp missing | 312 | malformed (box) | same |
| boxes: ftyp of 9 bytes | 329 | malformed (box) | same |

### Packed packet header inconsistencies

| Stream | Bytes | `Limits.strict` | Default limits |
|---|---|---|---|
| PPM: control | 99 | decodes, 16 × 16, 1 ch. | same |
| PPT: control | 95 | decodes, 16 × 16, 1 ch. | same |
| PPM: Nppm = 2^32-1 | 99 | malformed (marker) | same |
| PPM: Nppm cut | 94 | malformed (marker) | same |
| PPM: no data | 92 | malformed (marker) | same |
| PPM: repeated Zppm | 111 | malformed (marker) | same |
| PPM: two chunks for one tile-part | 111 | malformed (tier2) | same |
| PPM: 5000 empty chunks | 20092 | limit `tileParts` (marker) | malformed (tier2) |
| PPM: headers cut | 98 | truncated (tier2) | same |
| PPM: headers left over | 100 | malformed (tier2) | same |
| PPM and PPT together | 107 | malformed (marker) | same |
| PPT: no data | 92 | malformed (marker) | same |
| PPT: repeated Zppt | 100 | malformed (marker) | same |
| PPT: headers cut | 94 | truncated (tier2) | same |
| PPT: headers left over | 101 | malformed (tier2) | same |
| PPT: in the main header | 95 | malformed (marker) | same |

### `TLM`/`PLT`/`CRG` and segment-length lies

| Stream | Bytes | `Limits.strict` | Default limits |
|---|---|---|---|
| TLM: tile 65535, length 2^32-1 | 259 | decodes, 16 × 16, 1 ch. | same |
| TLM: length 0 for every tile-part | 453 | decodes, 16 × 16, 1 ch. | same |
| TLM: ST = 3 | 255 | malformed (marker) | same |
| TLM: reserved bits | 255 | malformed (marker) | same |
| TLM: a partial entry | 256 | malformed (marker) | same |
| TLM: repeated Ztlm | 263 | malformed (marker) | same |
| PLT: lengths of 2^32-1 | 267 | decodes, 16 × 16, 1 ch. | same |
| PLT: length 2^32 | 257 | malformed (marker) | same |
| PLT: unfinished length | 253 | malformed (marker) | same |
| PLT: more lengths than packets | 60252 | decodes, 16 × 16, 1 ch. | same |
| CRG: shorter than Csiz pairs | 253 | malformed (marker) | same |
| segment: length 0 | 251 | malformed (marker) | same |
| segment: length 1 | 251 | malformed (marker) | same |
| segment: length 65535 past the end | 251 | truncated (marker) | same |
| segment: COM without Rcom | 251 | truncated (marker) | same |
| segment: Part 2 MCT, MCC and MCO | 271 | decodes, 16 × 16, 1 ch. | same |
| TLM: 40000 segments, repeated indices | 240090 | limit `markerSegments` (marker) | malformed (marker) |
| PPM: 40000 segments, repeated indices | 240090 | limit `markerSegments` (marker) | malformed (marker) |
| PPT: 40000 segments, repeated indices | 240090 | limit `markerSegments` (marker) | malformed (marker) |
| PLT: 40000 segments, repeated indices | 240090 | limit `markerSegments` (marker) | malformed (marker) |

### Excess levels and layers, step-size count

| Stream | Bytes | `Limits.strict` | Default limits |
|---|---|---|---|
| levels: 33 | 214 | malformed (marker) | same |
| levels: 255 | 247 | malformed (marker) | same |
| levels: 32 on 16x16 | 210 | limit `decompLevels` (marker) | decodes, 16 × 16, 1 ch. |
| levels: 32 on 1x1, 9/7 | 210 | limit `decompLevels` (marker) | decodes, 1 × 1, 1 ch. |
| levels: more than the QCD step sizes | 247 | malformed (marker) | same |
| levels: derived exponent too small | 88 | malformed (marker) | same |
| levels: QCD without step sizes | 240 | malformed (marker) | same |
| levels: quantisation style 31 | 241 | malformed (marker) | same |
| layers: 0 | 247 | malformed (marker) | same |
| layers: 65535, all empty | 196692 | limit `layers` (marker) | decodes, 16 × 16, 1 ch. |
| layers: 65535, data for one | 247 | limit `layers` (marker) | truncated (tier2) |
| layers: 65535 x 1024 precincts | 90 | limit `layers` (marker) | limit `packets` (marker) |
| layers: 16 x 16384 precincts | 90 | limit `packets` (marker) | truncated (tier2) |
| header: no COD | 233 | malformed (marker) | same |
| header: no QCD | 235 | malformed (marker) | same |
| header: two CODs | 261 | malformed (marker) | same |
| resolutions: 256 tiles x 16384 components x 33 | 52896 | limit `components` (marker) | limit `codeBlocks` (marker) |
| resolutions: 256 x 16384 x 33, one tile present | 49326 | limit `components` (marker) | limit `codeBlocks` (marker) |
| resolutions: 256 x 16384 x 33 by tile CODs | 56480 | limit `components` (marker) | limit `codeBlocks` (marker) |
| resolutions: one above the limit, by one tile COC | 52908 | limit `components` (marker) | limit `codeBlocks` (marker) |
| resolutions: 16 tiles x 100 components x 33 | 684 | limit `components` (marker) | unsupported (color) |

### Region-of-interest shift extremes

| Stream | Bytes | `Limits.strict` | Default limits |
|---|---|---|---|
| ROI: shift 0 | 254 | decodes, 16 × 16, 1 ch. | same |
| ROI: shift 37 on ordinary data | 254 | decodes, 16 × 16, 1 ch. | same |
| ROI: shift 255 on ordinary data | 254 | decodes, 16 × 16, 1 ch. | same |
| ROI: shift 255, nothing coded | 97 | decodes, 16 × 16, 1 ch. | same |
| ROI: shift 255, 255 zero bit-planes | 121 | decodes, 16 × 16, 1 ch. | same |
| ROI: component Csiz | 254 | malformed (marker) | same |
| ROI: style 1 | 254 | unsupported (marker) | same |
| ROI: twice for one component | 261 | malformed (marker) | same |

### Input that stops at once

| Stream | Bytes | `Limits.strict` | Default limits |
|---|---|---|---|
| input: empty | 0 | malformed (box) | same |
| input: SOC only | 2 | malformed (box) | same |
| input: SOC and SIZ markers only | 4 | truncated (marker) | same |
| input: 12 zero bytes | 12 | malformed (box) | same |
| input: larger than strict allows | 4194551 | limit `inputBytes` (box) | decodes, 16 × 16, 1 ch. |

## Behaviour worth knowing

* `ihdr` and `bpcc` are not compared with `SIZ`; `SIZ` governs, as in OpenJPEG. A `bpcc` that
  disagrees with `ihdr` is malformed.
* `TLM` and `PLT` contents are never used to locate data, so wrong lengths are harmless.
* Coding passes beyond `3K − 2` are dropped, not rejected (ledger decision 5.8).
* Nested superboxes are skipped as opaque bytes, so nesting depth costs nothing and
  `maxBoxDepth` is not reached by any stream here. No stream reaches `maxPrecincts` or
  `maxDecodedBytes` either: `maxCodeBlocks` and `maxWorkSamples` stop these inputs first.
