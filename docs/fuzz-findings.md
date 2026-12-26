# Fuzz findings: OpenJPEG on reversible components, and the lenient decoder

Tasks 9.7, 9.11, 9.24 and 9.27 (Plan.md §8.2, §8.6). `scripts/fuzz.sh --opj` compares our
raw component planes with `opj_decompress` 2.5.3 on every mutated stream both decoders accept. This page explains every
disagreement found on reversible (5/3) components: first in a 24 000-case campaign, then in one of
500 000 cases, then in the final strict campaign.

**Result.** No disagreement is a decoding error on our side. There are seven causes. The
case counts are those of the first campaign:

| group | cases | first divergent stage | classification |
|---|---|---|---|
| A. ROI threshold | 45 | ROI descaling (Annex H) | OpenJPEG deviates; also on a conforming stream |
| B. Missing tiles | 10 | tile placement | undefined by the standard |
| C. Lone odd sample | 2 | inverse 5/3 (F.3.6) | undefined by the standard |
| D. COC or POC before COD, QCC before QCD | 1 | main header | OpenJPEG deviates; also on a conforming stream |
| E. No packet for the finest resolutions | 0 | number of inverse 5/3 levels, tile placement | undefined by the standard |
| F. Bypass with ROI | 0 | Tier-1 (D.6) | OpenJPEG deviates; also on a conforming stream |
| G. POC: `CEpoc = 0`, POC in a tile-part | 0 | order of the packets | OpenJPEG deviates; also on a conforming stream |

The harness recognises all seven groups and their combinations, and reports only other
disagreements as new ([The harness](#the-harness-task-911)). It explains all 24 disagreements that a
campaign of 500 000 cases had left as new ([Campaign of task 9.24](#campaign-of-task-924)), and the
six that the final strict campaign had left by 23 December 2026, 19:15 UTC
([Campaign of task 9.27](#campaign-of-task-927)).
A second campaign (task 9.11) found no new disagreement, crash or limit escape, but two kinds of input that decode much too slowly
([Slow inputs](#slow-inputs-task-911)).

The lenient decoder has a mode of its own, with other checks: [The lenient mode](#the-lenient-mode-task-926).

## What is evidence and what is interpretation

* *Evidence*: outputs of the programs, and the OpenJPEG source at the pinned commit
  (`docs/differential.md`).
* *Interpretation*: what T.800 requires. **The text of T.800 was not available** for this
  triage. Clause numbers come from this repository's module docs where they cite them, and
  otherwise from memory (marked "from memory"). Check them against the standard before
  reporting anything upstream. Task 9.18 has since checked group A against the text
  (T.800 06/2019), task 9.24 groups C, D and E, and task 9.27 groups F and G.
* `Spec.Decode.decode` agreeing with the fast decoder is evidence that our code implements our
  reading. It is not independent evidence that the reading is right. It also shares the fast
  header parser, so it says nothing about group D.

## Campaign

4000 cases for each of the seeds 700, 1000, 1001, 1002, 1003 (tight limits) and 1004 (default
limits): 2706 streams accepted by us, 0 limit escapes, 0 crashes of our decoder.

| seed | accepted | agree | disagree | OpenJPEG crash | OpenJPEG reject | skipped |
|---|---|---|---|---|---|---|
| 700 | 429 | 368 | 12 | 4 | 1 | 44 |
| 1000 | 466 | 408 | 7 | 4 | 1 | 46 |
| 1001 | 433 | 369 | 10 | 4 | 1 | 49 |
| 1002 | 465 | 408 | 11 | 5 | 0 | 41 |
| 1003 | 449 | 395 | 7 | 4 | 0 | 43 |
| 1004 | 464 | 406 | 11 | 2 | 1 | 44 |

All OpenJPEG crashes are aborts (exit 134) on mutants of `bug_jpx-15.jpx`, a file already known
to crash it. They were counted, not analysed.

The runs used a scratch build of `Fuzz/Main.lean` with two changes: it saves every disagreeing
codestream, and it compares the public `decodeCodestream` instead of `decodeCodestreamNarrow`
(see [The harness](#the-harness-task-911)). Case numbers are the same. For seed 700 and seed 1001 the unmodified
comparison gave the same disagreements.

To regenerate a case (nothing derived from the T.803 files is committed):

```
lake build fuzz
.lake/build/bin/fuzz --seed 700 --start 155 --iters 1 --opj     # Fuzz/findings/diff-s700-i155.bin
```

Per case, the check was: `segment-dump` against the instrumented OpenJPEG (Tier-2 segments and
Tier-1 coefficients), then the final samples, then `Spec.Decode.decode` where the image has at
most 66 000 samples per component. In groups A–C, segments and coefficients are identical for
every code-block, so the divergence is later than Tier-1. The spec decoder was run on 56 of
the 58 cases and agreed with the fast decoder on all of them.

## A. ROI threshold: OpenJPEG deviates

Example: seed 700 case 155, `p0_15.j2k`, `setbyte@411=255`. All cases are mutants of `p0_03` /
`p0_15` (the same stream; signed 4-bit, ROI shift `s = 7`).

* **Ours**: a coefficient is ROI when its magnitude `m ≥ 2^s` (`Spec.Quant.roiUnshift`,
  `JPEG2000.Quant.unshift`).
* **OpenJPEG**: `opj_t1_clbl_decode_processor` (`t1.c`) compares `2^s` with its internal value
  `2m + 2^L`, where `L` is the lowest decoded bit-plane. A background coefficient with
  `m ≥ 2^(s−1)` is therefore taken for ROI and shifted down to almost nothing.
* **Evidence of cause**: with OpenJPEG's threshold changed to `2^(s+1)`, which is equivalent to
  `m ≥ 2^s`, its output equals ours on all 45 cases (before the correction of task 9.18 below).
* **Reading of T.800** (H.1 and H.2): the block has `Mb + s` bit-planes, and a coefficient is
  background when its first `Mb` bits are all zero, that is when `m < 2^s`. An encoder that
  follows H.2.2 chooses `s ≥ max Mb`, so background magnitudes up to `2^Mb − 1` are legal.
* **Checked against the text** (task 9.18, T.800 06/2019, H.1 steps 2 to 4): the threshold is as
  stated above, so OpenJPEG deviates. The text also showed an error of ours. Step 4 discards the
  first `s` bits of a background coefficient, so its planes from `Mb` to `s − 1` are dropped; we
  kept them. In a conforming stream they are zero. `roiUnshift` is corrected, and proved equal to a
  transcription of H.1 (`Spec.RoiMaxShift.roiUnshift_eq_H1`).
* **Other decoders** (source read): JasPer (`jpc_undo_roi`, `jpc_dec.c`) uses the threshold
  `m ≥ 2^s` and masks a background magnitude to its band's bit-planes, as we do now. OpenJPEG 2.5.3
  has no mask, and sets every coefficient of the component to 0 when `s ≥ 31`.
* **After the correction**: seeds 700 and 1004 give the same counts as before (18 A, 2 B, 1 D and
  the 2 cases of group C). Our samples changed in 20 of the 8000 cases, all mutants of `p0_03`,
  `p0_06` and `p0_15`. All 86 corpus files decode to the same bytes.

The mutations mostly corrupt codeword data and so produce larger background coefficients, but the
deviation does not need corruption. This 93-byte stream was made with our encoder and a header
rewrite. It is a 1×1, 8-bit image with a black pixel, one guard bit, `ε = 8`, `Mb = 8` and
`s = 8`; the coefficient is −128:

```
ff4fff510029000000000001000000010000000000000000000000010000000100000000000000000001070101
ff52000c00000001000004040001ff5c00042040ff5e0005000008ff90000a0000000000130001ff93c03f0010
07ffd9
```

Ours and `Spec.decode` give 0 (black), the encoded value; OpenJPEG gives 128 (grey).

This was a documented deviation (`Spec/Quant.lean`, ledger decision 5.1). New here is that it
explains most fuzz disagreements and affects a conforming stream.

## B. Missing tiles: undefined by the standard

Example: seed 700 case 256, `jpx_subsampling-12.jpx`, `setbyte@15=198`.

* The mutation enlarges the image or shrinks the tiles, so SIZ declares more tiles than the
  codestream contains. In the example `Ysiz` becomes 198, which gives 7 tiles, and only tile 0 is
  present. In the `bug_jpx-15` cases a `Psot` becomes 0, so that tile-part runs to EOC and
  swallows the next one.
* **Ours**: a missing tile decodes as all-zero coefficients, so every sample is the DC offset
  (128 at 8 bits, 2048 at 12 bits). This is ledger decision 5.5.
* **OpenJPEG**: the output plane is cleared to 0 before tiles are copied
  (`opj_j2k_update_image_data`, `j2k.c`) and missing tiles are never written.
* **Evidence of cause**: every OpenJPEG sample in the differing region is 0, every one of ours is
  the DC offset, and the region begins where the missing tiles begin.
* **Reading of T.800** (from memory): a codestream carries at least one tile-part for each tile,
  so these streams do not conform and the standard gives no value for the absent samples.

Neither side is wrong. Rejecting such streams in strict mode would also be defensible; that is a
policy decision.

## C. Lone odd sample: undefined by the standard

Cases: seed 700 cases 1190 and 1196, `jpx_numcomps-14.jpx`. Samples differ by exactly 1.

* The mutation sets `XOsiz = 2`. The tile-component then covers columns 2 to 31, and at the
  coarsest decomposition level the row is a single sample at the odd position 1.
* For such a signal the inverse 5/3 transform halves the sample (F.3.6). **Ours** rounds down,
  **OpenJPEG** divides towards zero. They differ for odd negative values.
* **Evidence of cause**: with OpenJPEG's five `/= 2` in `dwt.c` changed to a right shift, its
  output equals ours in both cases.
* **In OpenJPEG's source** (`dwt.c`): `opj_idwt53_h` and `opj_idwt53_v` do `tiledp[0] /= 2` when the
  line has one sample at an odd position, and a C division rounds towards zero.
* **Checked against the text** (task 9.24, F.3.6): a signal of length one gives "X(i0) to Y(i0)/2 if
  i0 is an odd integer", without a rounding rule. The forward transform doubles the sample, so a
  fully decoded value is always even.

Ledger decision 5.2 says valid streams cannot produce an odd value here. By reasoning (not
tested), a 5/3 stream truncated to fewer coding passes might, because mid-point reconstruction can
return an odd value. The result would still not be prescribed, since reconstruction of
truncated coefficients is left to the decoder.

The campaign of 500 000 cases had 18 more cases, mutants of `jpx_numcomps-14`, `jp2k-resetprob-6`,
`p1_07`, `p0_12` and `S2-31`. The emulation of this rounding reproduces every sample of all 18, in
two of them (`p1_07`) together with group B. An 89-byte stream is in `Tests/FuzzRegressions.lean`
(`loneOddSample`): coefficient −27, ours 114, OpenJPEG 115.

## D. Marker segments before COD or QCD: OpenJPEG deviates

T.800 gives the precedence without regard to order: main COC over main COD (A.6.1), main QCC over
main QCD (A.6.4), POC over the progression of the COD (A.6.6). Apart from SOC, SOT, SOD, EOC and SIZ,
"the marker segments can appear in any order within the respective headers" (A.3).
All three were checked against the text (task 9.24). OpenJPEG reads the segments one by one, and an
earlier one can lose its effect:

| order | in OpenJPEG (`j2k.c`) | effect |
|---|---|---|
| COC, then COD | `opj_j2k_read_cod` copies its parameters to every component (`opj_j2k_copy_tile_component_parameters`) | the COC is lost |
| QCC, then QCD | `opj_j2k_read_qcd` does the same (`opj_j2k_copy_tile_quantization_parameters`) | the QCC is lost |
| POC, then COD | `opj_j2k_read_poc` limits `LYEpoc` to the number of layers, which is still 0 | the POC entries describe no packet |

**Ours**: the order does not matter (`JPEG2000/Header.lean`).

* COC: seed 1004 case 3773, `p0_14.j2k`, `splice@51+11` (default limits). The splice inserts a COC for
  component 0 (3 levels, 32×32 blocks, style 52) before the main COD (5 levels, style 0). Tier-2
  already differs, for 46 of 48 code-blocks.
* QCC: seed 20001 case 28226 (`p0_14`) and seed 20002 case 170522 (`jpx_numcomps-14`).
* POC: seed 20001 case 89331 (`p0_16`) and seed 20002 case 247050 (`jp2k-resetprob-6`). No packet is
  read, so every coefficient is 0 and group E applies: the name is `D+E`. OpenJPEG writes the DC offset
  into an area of the size of the lowest resolution, and 0 elsewhere.

The mutants' images are meaningless either way, but conforming streams show the difference too. In
this 100-byte stream from our encoder (4×1, 8-bit), the COC holds the true style and the COD says
"terminate every pass":

```
ff4fff510029000000000004000000010000000000000000000000040000000100000000000000000001070101
ff53000900000004040001ff52000c00000001000004040401ff5c00044040ff90000a0000000000160001ff93
cfb41409dae0f96bffd9
```

Ours gives the encoded samples 10, 200, 37, 90; OpenJPEG rejects the stream. With the two marker
segments swapped, both give those samples. `Tests/FuzzRegressions.lean` has a stream for each of the
other two orders (`qcc-before-qcd`, `poc-before-cod`). Ours gives the 16 encoded samples; OpenJPEG
gives a wrong image without an error, and the right one with the segments in the usual order.

Moving the COC segments before the COD in the T.803 streams `p0_06`, `p1_01` and `p1_07` leaves
our output unchanged. OpenJPEG then decodes `p0_06` differently and rejects the other two.

**What is left without the COC** (task 9.27). Two cases of seed 20003 needed more than the removal of
the marker segment. In both, OpenJPEG gives the same output with the COC deleted, and equals ours
with the COC moved after the COD.

* *Too few exponents*: case 26618 (`p0_02`). The COD has more levels than the COC, and the QCD has
  10 exponents for the 16 sub-bands that result. Our parser refuses such a header. OpenJPEG sets the
  exponents it reads (`opj_j2k_read_SQcd_SQcc`) and leaves the others at 0. Evidence: with the COC deleted and
  the QCD filled up with zeros its output is the same, and with ones or eights it is not. The emulation fills
  up the QCD in this way. It does not if a QCC stands before the QCD, because then the exponents of that QCC remain.
* *A 9/7 component*: case 69149 (`buxI`). The COC says 5/3 and the COD 9/7. **Here, and only here, the
  harness allows a difference of 1 per sample.** OpenJPEG computes the 9/7 path in `float` and we compute it in
  fixed point, so equality cannot be expected: on the 9/7 components of the T.803 streams `p0_04`, `p0_06`,
  `p0_09`, `p1_02`, `p1_04`, `p1_05` and `p1_06` the two differ by at most 1 (component 0 of `p0_06`
  excepted; it has ROI). The tolerance holds for a component that is 5/3 in our reading and 9/7
  in every tile without the COC. Our public decoder decodes the stream without the COC for the comparison, and
  the changes of the other groups are not applied to that component. All other components are compared
  exactly.

Two streams of 128 bytes in `Tests/FuzzRegressions.lean` show the two cases (`coc-fewer-levels`,
`coc-reversible`). Ours gives the 16 encoded samples; OpenJPEG gives other samples without an error.

*Not emulated*: with the wrong parameters the packet headers are read as garbage. Our packet decoder
stops when they run past the data or give more zero bit-planes than the band can have, and OpenJPEG goes on. Such a
case is reported as new. Seen on two hand-made streams (the first one above, with 2 and 3 levels in the
COD), in no fuzz case.

The emulation covers the main header only. The same functions read tile-part headers, so the same
loss is to be expected there; no such case has turned up.

## E. No packet for the finest resolutions: undefined by the standard

Cases: seed 20002 case 178342 (`p0_15`) and, together with group A, case 68721 (`p0_03`). A flipped bit
makes the main POC cover resolution 0 only, so the progression has no packet for resolution 1.

* **Ours**: the missing coefficients are 0, and the image is reconstructed at full size.
* **OpenJPEG**: the smaller image is written, unscaled, into the full-size output; the rest is 0.
* **The rule**, per tile and per component. `opj_tcd_init_tile` sets `resno_decoded` to 0, and
  `opj_t2_decode_packets` raises it to the highest resolution of any packet in the progression. A
  packet counts even if the tile-part has no data left for it, so an ordinary truncated stream is
  not affected. `opj_tcd_dwt_decode` then stops at that resolution, and `opj_j2k_update_image_data`
  copies the image of that resolution to *its own* coordinates (those of the tile-component divided
  by `2^(NL − r)`), minus the origin of the component.
* **Several tiles**: the small image of a later tile can land on the area of an earlier one, and the
  tile decoded last wins. A tile is decoded when its last tile-part (`TNsot`) has been read, tiles
  without a known number at the end of the codestream (`opj_j2k_read_tile_header`). Checked with a
  stream of two tiles in both orders.
* With a component transform, components 0 to 2 must stop at the same resolution; otherwise
  `opj_tcd_mct_decode` fails and OpenJPEG rejects the stream.
* **Checked against the text** (task 9.24): with a POC, "the progression of every packet in the
  codestream […] shall be defined in one or more POC marker segments" (A.6.6, B.12.2), and a packet
  without data must still appear as an empty packet. A progression that leaves out a resolution
  therefore does not conform, and the standard gives no value for the samples.

`Tests/FuzzRegressions.lean` has one stream with one tile and one with two.

## F. Bypass with ROI: OpenJPEG deviates

Cases: seed 20003 cases 69887, 196005 and 323299, all mutants of `p0_03`, together with group A. A flipped
bit changes the code-block style in the COD from 0 to 1 (selective arithmetic coding bypass); the
component has ROI shift `s = 7`.

* **Ours**: the raw passes start in the fifth bit-plane of the code-block, that is with pass 10
  (`Spec.Tier1.isRawPass`), with or without ROI.
* **OpenJPEG**: `opj_t1_decode_cblk` (`t1.c`) starts with `bpno_plus_one = roishift + cblk->numbps` and
  takes a segment as raw if `bpno_plus_one <= cblk->numbps - 4`. The first number includes the ROI shift
  and the second does not, so the raw passes start `s` bit-planes late, with pass `10 + 3s`.
* **The segments do not change.** `opj_t2_init_seg` (`t2.c`) counts passes: 10, then 2 and 1 in
  turn. OpenJPEG thus reads the same segments as we do, but decodes the raw ones among the
  passes 10 to `9 + 3s` with the arithmetic decoder. It decides once per segment, for its first pass. That
  is the same as deciding per pass, since the two passes of a raw segment lie in one bit-plane.
* **Evidence of cause**: an OpenJPEG with three changes gives exactly our output in all three cases:
  `numbps + roishift - 4` in that line, the threshold of group A, and the mask of background coefficients to
  `Mb` bit-planes (H.1 step 4, see group A). Without any one of the three at least 132 of the 65 536
  samples differ. The emulation of group A has neither the correct threshold nor the mask, so the cases are `A+F`.
* **Checked against the text** (task 9.27, T.800 06/2019, D.6 and Table D.9): the arithmetic coder is bypassed
  "starting in the fifth significant bit-plane of the code-block"; the "first bit-plane of a code-block
  with a non-zero element" is number 1. The rule has no exception for ROI. After Maxshift the
  block has `Mb + s` bit-planes (H.2.1, informative, Equation H-3) and the coefficients are "entropy coded as usual".
  A note in D.6 mentions bypass with ROI as less efficient, not as excluded.

A conforming stream shows the difference too. This one has 137 bytes: 4×1, 8-bit, 5/3 without decomposition,
one guard bit, `ε = 8`, `Mb = 8`, `s = 8`, the first two samples in the ROI. The block has 15 bit-planes and
43 passes. The encoder in `Encode/` has neither bypass nor ROI. The stream was made with its marker, packet-header
bit and MQ writers and the bypass encoder in `Tests/Tier1Spec.lean`:

```
ff4fff510029000000000004000000010000000000000000000000040000000100000000000000000001070101
ff52000c00000001000004040101ff5c00042040ff5e0005000008ff90000a00000000003f0001ff93dff86062
850a142850a142850a096e134aff7f4aff7f0aff7f0aff7fc2ff7fc2ff7f25ff7f25ff7f15ff7f35ff7f25ff7f
ffd9
```

Ours and `Spec.Decode` give the encoded samples 10, 200, 37, 90. OpenJPEG gives 12, 207, 126, 230, and
with the one line changed 10, 200, 37, 90. Group A plays no part here, because every
background magnitude is below `2^(s−1)`. With the third sample 0 it does, and both changes are needed
(`bypass-roi-black` in `Tests/FuzzRegressions.lean`).

OpenJPEG's own encoder follows the rule of the text. A lossless 32×32 image from `opj_compress -n 2`
survives `opj_decompress` with `-M 1` (bypass) alone and with `-ROI c=0,U=7` alone, but not with both.
Our decoder, and OpenJPEG with the one line changed, return the image also with both.

## G. POC with `CEpoc = 0` or in a tile-part header: OpenJPEG deviates

Both follow from `opj_j2k_read_poc` (`j2k.c`). The emulation has one switch for them.

* **`CEpoc = 0`** means 256 components (Table A.32: "0 is interpreted as 256"). OpenJPEG takes it as
  0, so the entry describes no packet. Case: seed 20004 case 105168 (`p0_03`), where a changed byte sets
  `CEpoc` of the main POC to 0. With that byte set to 255 OpenJPEG equals ours.
* **A POC in a tile-part header** replaces the main POC (A.6.6, B.12.3: the progressions of the main COD and
  the main POC "are overridden"). OpenJPEG appends its entries to those of the main POC, which the tile has
  inherited (`opj_j2k_copy_default_tcp_and_create_tcd`). No fuzz case has shown this yet.

`Tests/FuzzRegressions.lean` has a conforming stream for each (`poc-cepoc-0`, `poc-in-tile-part`). Ours gives
the 16 encoded samples, OpenJPEG a wrong image without an error. In the first no packet is read, so
group E applies as well.

## Slow inputs (task 9.11)

Both decode correctly, stay within `Limits` and take time linear in the image, but far too much of
it. The first is fixed (task 9.16: 1.7 CPU s for the 334-byte stream, A6 in `docs/adversarial.md`); the
second too (tasks 9.17 to 9.19: 0.34 s, A7). The times below are from before the fixes. With `Limits.strict` the first costs at most about 0.03 s and the second about
2.5 s (calculated from the costs per unit below). Times are from a shared 8-core arm64 machine.

**Many small tiles.** Tiles with one sample per component cost about 13 µs of wall time and
25 µs of CPU time per tile-component. The tiles need not be present: the 334-byte stream below
declares 65535 of them and contains one. The default limits allow 4 M tile-components
(`maxCodeBlocks`), which this stream reaches.

| tiles × components | bytes | 1 thread: wall / CPU | 8 threads: wall / CPU |
|---|---|---|---|
| 65535 × 4 | 94 | 4.8 s / 7.7 s | 4.9 s / 9.7 s |
| 65535 × 16 | 142 | 14.8 s / 24.6 s | 15.6 s / 34.0 s |
| 65535 × 64 | 334 | 54.8 s / 95.1 s | 50.0 s / 113.2 s |

Found as seed 9111 case 2723 (default limits). The streams of the table: a `65535 × 1` image with
`1 × 1` tiles, 8-bit components without sub-sampling, 5/3, no decomposition, one layer, 64 × 64
code-blocks, and one tile-part (tile 0) that holds one zero byte (an empty packet) per component.
Stack samples fall in the tile pipeline (`TileDispatch.tilePar`, `Parallel.slideTiles`), in part in
creating and joining tasks. The cost by stage was not measured.

**One large coefficient.** A single changed byte in a 9/7 stream can make one coefficient leave the
range of the compact path. The decoder then repeats the component with arbitrary-precision
integers (`IrreversibleDispatch.component`, `WideDWT97.idwt97`, `WideICT.ictInverse`).
`_00042.j2k` (1920 × 1080, 3 components) decodes in 0.06 s; with byte 296 set to 223 it takes 3.7 s,
about 0.6 µs per sample, or some 160 s extrapolated to `maxWorkSamples`. Found as seed 9111 case 831
(default limits); mutants of `p0_06` show the same at 0.1 s.

## The harness (task 9.11)

`opjDiff` compares the public `decodeCodestream`. Before, it called `decodeCodestreamNarrow`, whose
exact-rational 9/7 fallback stalled seed 700 case 1135 for 3 min 42 s; that case now takes 0.1 s.
Neither `JPEG2000.decode` nor `decodeCodestream` can reach `decodeCodestreamNarrow`.

**Known groups.** On a disagreement the harness runs our decoder again with OpenJPEG's documented
behaviour built in (`emulate` in `Fuzz/OpenJPEG.lean`, one switch per group). The case is *known* only if

* the unchanged emulation gives every sample of our output, and
* the emulation with **every** change that the stream can trigger gives every sample of OpenJPEG's.

"Gives" means equality, except for a component that is 9/7 for OpenJPEG because it lost a COC, where a
difference of 1 is allowed (group D).

OpenJPEG always has all seven behaviours, so the harness does not search for a combination that
fits. It only leaves out of the name the changes that make no difference, as in `known: group A+E`.

Everything else is new and makes the exit status 1. `Tests/FuzzRegressions.lean` checks for each group
that OpenJPEG's output is recognised, and that it is not when any one sample is changed. Seeds 700
and 1004 give the 23 disagreements of the table above: 18 A, 2 B, 2 C, 1 D, none new.

**Time and memory.** The cases run in a worker process. A thread in it ends the worker when one call
of the decoder uses more than `--timeout-ms` of CPU time (10 s with tight limits, 120 s with default
limits; or ten times that in wall time), or when resident memory passes `--mem-cap-mb` (512 MB and
5120 MB). The parent saves the input, counts the case as `HANG` or `MEMORY`, and continues with the
next one. A worker that dies in the decoder for any other reason is a `CRASH`. The peak memory of
each decode is also checked after the call, so a short spike is not missed.

The memory cap covers the whole process, which already holds about 150 to 250 MB for the seeds and
the allocator. It is a coarse check, not a measurement of the bounds in `docs/resources.md`.

**A long campaign** (task 9.5). Case `i` depends only on the seed and `i`, so different seeds are
independent. Give each process its own findings directory:

```
lake build fuzz
.lake/build/bin/fuzz --seed 20001 --iters 250000 --opj --limits tight   --findings Fuzz/findings/s20001
.lake/build/bin/fuzz --seed 20002 --iters 250000 --opj --limits default --findings Fuzz/findings/s20002
```

Throughput with `--opj` was 58 to 103 cases per CPU second, OpenJPEG included, so each line is
roughly one CPU hour. The summary gives the CPU time of the campaign with all its children, the
cases per result class, crashes, hangs, memory aborts, limit escapes, new and known disagreements,
slow cases and the largest peak memory. Exit status: 0 clean; 1 for a crash, hang, escape or new
disagreement; 2 if the harness itself failed. To split one seed instead, use
`--start 250000 --iters 250000`.

To compare thread counts, run the same command with `--digest` under `LEAN_NUM_THREADS=1` and `=8`
and compare `cut -f1-7` of the two `cases-*.tsv` logs.

### Campaign of task 9.11

| seed | limits | cases | accepted | agree | A | B | D | new | OpenJPEG crash / reject | skipped |
|---|---|---|---|---|---|---|---|---|---|---|
| 9110 | tight | 3000 | 321 | 285 | 5 | 1 | 0 | 0 | 3 / 0 | 27 |
| 9111 | default | 3000 | 348 | 303 | 6 | 2 | 0 | 0 | 1 / 2 | 34 |
| 9112 | tight | 2000 | 220 | 196 | 4 | 1 | 0 | 0 | 1 / 0 | 18 |
| 9113 | default | 2000 | 215 | 180 | 2 | 0 | 0 | 0 | 2 / 1 | 30 |

No crash, hang, memory abort or limit escape. The largest peak memory was 236 MB with tight and
604 MB with default limits. All OpenJPEG crashes are again on mutants of `bug_jpx-15.jpx`: six aborts
and one segmentation fault (seed 9112 case 1330). Seeds 9112 and 9113 ran with 1 and with 8 threads: result class, error text
and the digest of all samples were the same for all 4000 cases. Most of these images are small, so
this exercises the parallel paths only lightly.

### Campaign of task 9.24

A campaign on commit `095b656` (seed 20001 with tight and 20002 with default limits, 250 000 cases
each) had left 24 disagreements as new. Replayed, all are known: 16 C, 2 B+C, 2 D, 2 D+E, 1 E and
1 A+E. None is an error of our decoder.

A fresh campaign with the extended emulation, 0.09 CPU hours in all:

| seed | limits | cases | accepted | agree | A | B | C | D | D+E | new | OpenJPEG crash / reject | skipped |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 30001 | tight | 30000 | 3396 | 2983 | 43 | 17 | 1 | 3 | 0 | 0 | 17 / 7 | 325 |
| 30002 | default | 30000 | 3633 | 3187 | 55 | 29 | 2 | 1 | 1 | 0 | 34 / 10 | 314 |

No crash, hang, memory abort or limit escape. Six cases with default limits were slow; the slowest
took 1.7 s of CPU time.

### Campaign of task 9.27

The final strict campaign (seeds 20003 with tight and 20004 with default limits) had left six
disagreements as new by 23 December 2026, 19:15 UTC. All are known now, and none is an error of our decoder:

| seed | limits | case | stream | group |
|---|---|---|---|---|
| 20003 | tight | 69887, 196005, 323299 | `p0_03` | A+F |
| 20003 | tight | 26618 | `p0_02` | D (too few exponents) |
| 20003 | tight | 69149 | `buxI` | D (9/7 component) |
| 20004 | default | 105168 | `p0_03` | G |

To run them again:

```
lake build fuzz
for i in 69887 196005 323299 26618 69149; do
  .lake/build/bin/fuzz --seed 20003 --start $i --iters 1 --opj --limits tight
done
.lake/build/bin/fuzz --seed 20004 --start 105168 --iters 1 --opj --limits default
```

Seeds 700 and 1004 (4000 cases each) give the same results for every case as before the change.
A fresh campaign with the extended emulation, 0.07 CPU hours:

| seed | limits | cases | accepted | agree | A | B | C | D | new | OpenJPEG crash / reject | skipped |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 20005 | tight | 30000 | 3315 | 2881 | 57 | 19 | 1 | 1 | 0 | 22 / 2 | 332 |

No crash, hang, memory abort, limit escape or slow case. No case of group F or G came up; for these
the evidence is the four cases above and the streams in `Tests/FuzzRegressions.lean`.

## The lenient mode (task 9.26)

`fuzz --lenient` runs each case through `decodeCodestream` and `decodeCodestreamLenient`, and a JP2 file
also through `decode` and `decodeLenient`, under the same watchdog, memory cap and minimiser. Files:
`Fuzz/Lenient.lean` (the mode), `Fuzz/LenientCheck.lean` (the checks), `Fuzz/MutateLenient.lean` (the
mutations).

**Checks.** The first three make the exit status 1.

* *Crash, hang, memory abort*, as in the strict mode.
* *Limit escape.* The counts are written again from the formulas of T.800 and do not call the decoder's
  own checks: tiles, tile-components, tile-component-resolutions, code-blocks, precincts, packets, layers,
  levels, tile-parts, markers, `POC` entries, packet lengths, samples of the image and of a tile, decoded
  bytes, and the geometry of every plane. Tile-parts and markers are also counted in the input,
  because the header does not list skipped tile-parts. The coding passes that were kept are
  counted in the code-blocks of a second Tier-2 run, since the result of a decode does not hold them.
  That run uses the decoder's own packet step, so only the count is independent.
* *S5.* If strict decoding accepts, lenient decoding gives the same samples and an empty report. If
  strict decoding fails, the report is not empty, and after a limit error there is no image.
* *CPU time.* A case is slow if lenient decoding takes more than 10 times the reference and more than
  100 ms, twice in a row. The reference is the strict time if strict decoding accepts. If it fails, it
  may have stopped early. The reference is then the largest of its time, the strict time of the seed
  file, and the strict time of a sound stream with the same main header and empty packets.

On the 86 seed files the counts equal those of the decoder.

**The checks find a real error.** With the fix of task 9.22 removed in a scratch copy, both streams of
`Tests/Lenient.lean` (`fallback`) give `ESCAPE tile-component-resolutions 8448000 > 4194304`. A campaign on
that copy found the error without them, at case 687 of seed 5 with default limits (202 tiles, 2000
components, 11028000 resolutions).

**Mutations.** Three quarters come from `Fuzz/MutateLenient.lean`, the others from the strict mode. They
damage one tile-part and correct the lengths around it. One case in 25 is a synthetic stream of many
empty tiles, close to a limit; no seed file comes near `maxCodeBlocks`. Strict campaigns keep their cases:
the first 3000 cases of seed 700 give the same log as before, and `Tests/FuzzRegressions.lean` pins a digest.

**Repairs reached.** Accepted cases with an entry of each kind in the report, per 1000 cases with tight limits
(strict mutations: 5000 cases of seed 7; new ones: 80 000 cases of seed 26001), and in total:

| repair | mutations of the strict mode | new mutations | cases in the campaign below |
|---|---|---|---|
| container | 68.6 | 46.7 | 6065 |
| codestream: no EOC | 12.4 | 23.2 | 3146 |
| codestream: no SOT | 162.0 | 104.6 | 13837 |
| codestream: PPM chunks | 0.0 | 7.8 | 1036 |
| tile-part: past the end | 106.2 | 81.2 | 10981 |
| tile-part: Psot = 0 | 0.8 | 5.5 | 779 |
| tile-part: SOT fields | 34.6 | 43.7 | 5960 |
| tile-part: Isot | 5.8 | 31.6 | 4276 |
| tile-part: TPsot order | 8.4 | 114.8 | 15552 |
| tile-part: TNsot differs | 0.2 | 5.0 | 879 |
| tile-part: header | 65.4 | 98.9 | 13505 |
| tile: part count | 141.6 | 171.7 | 23197 |
| tile: PPT order | 0.4 | 11.6 | 1638 |
| tile: PLT order | 0.0 | 12.1 | 1507 |
| tile: packed headers | 0.0 | 0.0 | 0 |
| tile: parameters | 0.4 | 56.3 | 7837 |
| packets: SOP or EPH | 15.4 | 14.6 | 1884 |
| packets: body | 105.6 | 100.6 | 13279 |
| packets: headers left over | 0.0 | 12.2 | 1604 |
| packets: header | 157.0 | 208.4 | 27855 |
| code-block | 0.0 | 0.0 | 0 |

The two kinds without a case cannot be reached, by reading the code. `PPT` data in a codestream with `PPM` is refused
in the tile-part header, and every tile-part has its `PPM` chunk once the numbers were compared. A
code-block has only ranges that the packet decoder took from the tile data, surplus passes are dropped
before the check, and Tier-2 splits the passes into segments by the rule that Tier-1 checks.
`Tests/Lenient.lean` tests the second repair on a changed packet store.

### Campaign of task 9.26

| seed | limits | cases | lenient accepts | strict accepts | crash, hang, memory | limit escapes | S5 broken | slow | peak memory |
|---|---|---|---|---|---|---|---|---|---|
| 26001 | tight | 80000 | 56204 | 10228 | 0 | 0 | 0 | 0 | 231 MB |
| 26002 | default | 25000 | 19443 | 3422 | 0 | 0 | 0 | 6 | 1435 MB |
| 26003 | default | 25000 | 19462 | 3422 | 0 | 0 | 0 | 3 | 1061 MB |

1.5 CPU hours, no error of the decoder. "Strict accepts" is the result of `decodeCodestream`. The nine slow cases are all
synthetic streams with default limits, and all are explained:

* *Eight cases* end in `limitExceeded codeBlocks` after 0.1 to 0.4 s of CPU time, where strict decoding
  stops after a few milliseconds. Some of their tiles repeat a `COC`. Such a tile counts 0 in the first count of the
  resolutions, because strict decoding ends there. Lenient decoding merges the other tiles, leaves
  this one out and counts again (task 9.22). The first count bounds that work, so it is linear in
  `maxCodeBlocks`.
* *One case* (seed 26002 case 23018, 1.5 s) has precincts of 2 × 2 samples, and the reference
  stream of the harness has the largest precincts. Strict decoding of the same tiles with empty packets
  takes 1.1 s, lenient decoding of them 1.3 s.

The most expensive accepted cases took 7 to 9 s of CPU time on a busy machine (4 to 5 s when run
again): 2 to 4 million empty tile-component-resolutions from 11 to 290 kB. Strict decoding of the same
tiles with empty packets takes as long, so this is not a cost of the lenient mode.

Before the reference included the sound stream with the same main header, mutants of `p1_06`, `S2-22` and
`S2-30` counted as slow too. In each a flipped bit in `SIZ` had made the image or the number of tiles much
larger.

Seed 26010 (1000 cases, default limits, `--digest`) gave the same results with 1 and with 8 threads.

### A long lenient campaign

```
lake build fuzz
.lake/build/bin/fuzz --lenient --seed 27001 --iters 400000 --limits tight   --findings Fuzz/findings/l27001
.lake/build/bin/fuzz --lenient --seed 27002 --iters 200000 --limits default --findings Fuzz/findings/l27002
```

Throughput was 40 cases per CPU second with tight and 15 with default limits, so the first line takes
about 3 CPU hours and the second about 4. `scripts/fuzz.sh --lenient --jobs 4 --iters 100000 --seed 27001` runs four seeds side by side.
`--replay FILE --lenient` shows the checks for one file, `--start K --iters 1` runs one case again, and
`--old-mutations` uses the inputs of the strict mode. The log has the strict result class and the repairs in
columns 4 and 5; its first seven columns can be compared between thread counts as in the strict mode.

Not covered: decoding at a reduced resolution (`reduce > 0`), and comparison of repaired images with another
decoder, for which no reference exists.

### Final lenient campaign (task 9.5, 2026-12-23 and 2026-12-26)

Build `b78be29`; no file under `JPEG2000/` changed since. Seeds 27001 and 27003 with `--limits tight`
(100,000 cases each), 27002 and 27004 with `--limits default` (50,000 each), run in parts with
`--start`. The case records of all 300,000 cases were checked for gaps.

| limits | cases | crash, hang, memory | limit escapes | S5 broken | peak memory |
|---|---|---|---|---|---|
| tight | 200,000 | 0 | 0 | 0 | 358 MB |
| default | 100,000 | 0 | 0 | 0 | 2717 MB |

0.82 CPU hours in the decoder; no case took more than 6.5 s of CPU. 11 cases were slow (over 10 times the
reference), all synthetic streams with very many tiles, components or resolutions.

## Suggested follow-up tasks

1. Reduce the cost of a small tile-component (first slow input above).
2. Give the wide 9/7 and ICT path a fixed-width kernel (second slow input above).
3. Decide whether strict mode should reject codestreams with missing tiles (group B).
4. Report groups A, D, F and G to OpenJPEG (all checked against the text of T.800).
