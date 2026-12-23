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

The campaign also showed that the harness itself can stall for minutes (last section).

## What is evidence and what is interpretation

* *Evidence*: outputs of the programs, and the OpenJPEG source at the pinned commit
  (`docs/differential.md`).
* *Interpretation*: what T.800 requires. **The text of T.800 was not available** for this
  triage. Clause numbers come from this repository's module docs where they cite them, and
  otherwise from memory (marked "from memory"). Check them against the standard before
  reporting anything upstream.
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
(see the last section). Case numbers are the same. For seed 700 and seed 1001 the unmodified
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
  `m ≥ 2^s`, its output equals ours on all 45 cases.
* **Reading of T.800** (H.1 and H.2): the block has `Mb + s` bit-planes, and a coefficient is
  background when its first `Mb` bits are all zero, that is when `m < 2^s`. The encoder must
  choose `s ≥ max Mb`, so background magnitudes up to `2^s − 1` are legal.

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

## Harness: `--opj` can stall for minutes

`opjDiff` in `Fuzz/Main.lean` calls the older `decodeCodestreamNarrow`, not the decoder behind
`JPEG2000.decode`. On some `p0_06` mutants this older function falls back to exact rational
arithmetic for the 9/7 transform (`DWT97.idwt97Spec`, seen in stack samples). This is the slow
path of ledger task 9.6.

Reproducer: seed 700 case 1135. `JPEG2000.decode` takes 0.16 s, but the harness run takes 3 min
42 s on a shared machine. Comparing `decodeCodestream` instead takes 3.6 s including start-up.
Task 9.6 was closed on campaigns without `--opj`, which cannot reach this path. The public
decoder is not affected, but any caller of `decodeCodestreamNarrow` is.

With `decodeCodestream` in place there were 28 cases above the harness's slow threshold (10× the
seed time, floor 100 ms), the slowest 1.5 s. The machine was loaded and they were not
investigated.

## Suggested follow-up tasks

1. `Fuzz/Main.lean`: compare `decodeCodestream` in `opjDiff`, and count groups A, B and D
   separately so that a new kind of disagreement stands out.
2. `decodeCodestreamNarrow`: bound the exact-rational fallback, or document that the function is
   not for untrusted input. This reopens part of 9.6.
3. `Tests/`: add the two streams printed above as regression tests with their expected samples.
4. Decide whether strict mode should reject codestreams with missing tiles (group B).
5. After checking the clauses against the text of T.800, report groups A and D to OpenJPEG.
