# Fuzz findings: disagreements with OpenJPEG on reversible components

Task 9.7 (Plan.md §8.2, §8.6). `scripts/fuzz.sh --opj` compares our raw component planes with
`opj_decompress` 2.5.3 on every mutated stream both decoders accept. This page explains every
disagreement found on reversible (5/3) components in a 24 000-case campaign.

**Result.** No disagreement is a decoding error on our side. There are four causes:

| group | cases | first divergent stage | classification |
|---|---|---|---|
| A. ROI threshold | 45 | ROI descaling (Annex H) | OpenJPEG deviates; also on a conforming stream |
| B. Missing tiles | 10 | tile placement | undefined by the standard |
| C. Lone odd sample | 2 | inverse 5/3 (F.3.6) | undefined by the standard |
| D. COC before COD | 1 | main header | OpenJPEG deviates; also on a conforming stream |

The harness now recognises groups A, B and D and reports only other disagreements as new
([The harness](#the-harness-task-911)). A second campaign (task 9.11) found no new disagreement,
crash or limit escape, but two kinds of input that decode much too slowly
([Slow inputs](#slow-inputs-task-911)).

## What is evidence and what is interpretation

* *Evidence*: outputs of the programs, and the OpenJPEG source at the pinned commit
  (`docs/differential.md`).
* *Interpretation*: what T.800 requires. **The text of T.800 was not available** for this
  triage. Clause numbers come from this repository's module docs where they cite them, and
  otherwise from memory (marked "from memory"). Check them against the standard before
  reporting anything upstream. Task 9.18 has since checked group A against the text.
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
* **Reading of T.800** (from memory): F.3.6 gives `X = Y/2` with no rounding rule. The forward
  transform doubles the sample, so a fully decoded value is always even.

Ledger decision 5.2 says valid streams cannot produce an odd value here. By reasoning (not
tested), a 5/3 stream truncated to fewer coding passes might, because mid-point reconstruction can
return an odd value. The result would still not be prescribed, since reconstruction of
truncated coefficients is left to the decoder.

## D. COC before COD: OpenJPEG deviates

Case: seed 1004 case 3773, `p0_14.j2k`, `splice@51+11` (default limits).

* The splice inserts a COC marker for component 0 (3 levels, 32×32 blocks, style 52) *before* the
  main COD (5 levels, style 0). This is the only case where Tier-2 already differs: 46 of 48
  code-blocks.
* **Ours**: the main COC overrides the main COD whatever their order (`JPEG2000/Header.lean`).
* **OpenJPEG**: `opj_j2k_read_cod` copies the COD parameters to every component
  (`opj_j2k_copy_tile_component_parameters`), which discards a COC already read.
* **Reading of T.800** (A.6.1 and A.6.2; marker order from memory): a main COC overrides the main
  COD for its component, and after SIZ the main-header marker segments may come in any order.

The mutant's packets were coded with the COD parameters, so its image is meaningless either way.
Conforming streams show the difference too. In this 100-byte stream from our encoder (4×1,
8-bit), the COC holds the true style and the COD says "terminate every pass":

```
ff4fff510029000000000004000000010000000000000000000000040000000100000000000000000001070101
ff53000900000004040001ff52000c00000001000004040401ff5c00044040ff90000a0000000000160001ff93
cfb41409dae0f96bffd9
```

Ours gives the encoded samples 10, 200, 37, 90; OpenJPEG rejects the stream. With the two marker
segments swapped, both give those samples.

Moving the COC segments before the COD in the T.803 streams `p0_06`, `p1_01` and `p1_07` leaves
our output unchanged. OpenJPEG then decodes `p0_06` differently and rejects the other two.

## Slow inputs (task 9.11)

Both decode correctly, stay within `Limits` and take time linear in the image, but far too much of
it. The first is fixed (task 9.16: 1.7 CPU s for the 334-byte stream, A6 in `docs/adversarial.md`); the
second too (tasks 9.17 and 9.18: 0.34 s, A7). The times below are from before the fixes. With `Limits.strict` the first costs at most about 0.03 s and the second about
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
behaviour built in (`emulate`): the threshold of group A, the zero fill of group B, the dropped COC
of group D, or a combination that the stream makes possible. The case is *known* only if

* the unchanged emulation gives every sample of our output, and
* the changed one gives every sample of OpenJPEG's.

Everything else is new and makes the exit status 1. Changing one sample of OpenJPEG's output in seed
700 cases 155 and 256 turns both from known to new. Seeds 700 and 1004 give the 23 disagreements of
the table above: 18 A, 2 B, 1 D, and the 2 cases of group C.

Group C has no emulation and **counts as new**; the report adds `(lone odd sample: group C?)` when the
stream has such a sample. Two of the 34 000 cases of both campaigns are in group C.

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

## Suggested follow-up tasks

1. Reduce the cost of a small tile-component (first slow input above).
2. Give the wide 9/7 and ICT path a fixed-width kernel (second slow input above).
3. Decide whether strict mode should reject codestreams with missing tiles (group B).
4. Report group A to OpenJPEG (checked against the text of T.800 by task 9.18), and group D after the
   same check.
