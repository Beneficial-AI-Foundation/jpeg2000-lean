# Performance baseline and targets

## Purpose

Plan section 6 sets the speed target for the decoder, measured on the 16 streams with
role `benchmark` in the manifest's `files` and `pdf_jpx` lists:

* single-threaded decode within **2x** of OpenJPEG's single-threaded time;
* faster than that single-threaded time with parallel tasks on a multi-core machine (the reading of
  §6 recorded in the ledger, 8.1b2; eight-threaded OpenJPEG is reported next to it).

For M8 use matched process measurements on the fixed set. The original 15-file baseline,
its budgets, and the earlier measurements and errors are preserved below.

## Current method (wave 41, task 8.1b1)

```sh
scripts/bench.sh --runs 5                           # paired serial processes and native stages
scripts/bench.sh --files issue19517-8.jpx --runs 1 --no-stages --verbose
lake exe bench --files cthead1.j2k --reduce 1 --runs 1 --csv
scripts/bench-openjpeg.sh --files cthead1.j2k --threads 4 --runs 5 --csv
```

* Both wrappers select the same manifest entries and verify the input SHA-256 outside the
  clock. `--manifest` and `--root` select alternate locations. One fixed stream has
  `benchmark_reduce: 1`, the others use zero. The independent PDF differential retains
  its `reduce: 2`. An explicit `--reduce` is an exploratory run.
* The serial process calls `JPEG2000.decode {} data { reduce }` under the default limits,
  then `Image.interleaved8` with OpenJPEG scaling and opacity included. It writes the
  raster to a fresh P5/P6/P7 file. OpenJPEG 2.5.3 uses `-threads 1 -r R -p 8S`; at full
  resolution subsampled inputs also use `-upsample`. Both produce interleaved 8-bit
  output. For enumerated CMYK (`issue208.jp2`), OpenJPEG's uncompressed TIFF writer
  retains all four components; its PNM writer converts them to RGB. The Lean writer emits
  four-channel PAM for this row. The containers have different headers.
* The driver checks the actual written width, height, channel count and payload length
  after every child exits. Both codecs must agree on the shape. Fixed rows also check
  their known sizes. Pixels count the reduced reference grid once; raster bytes count
  one byte per written sample. The independent native sample count sums the component
  grids before display upsampling.
* Each warm-up and timed observation starts one compiled codec in a fresh process.
  Monotonic process wall time includes launching the system time utility and decoder,
  opening the input, decoding, packing, writing, closing and exiting. Both use the same
  temporary filesystem and normal buffered writes. The table reports the median wall
  time and the highest child peak RSS in KiB among the timed runs. Build, hash, validation,
  cleanup and warm-up are outside these statistics. Small rows include a measurable launch
  cost. `--verbose` prints individual wall/RSS observations. Each Lean process uses
  `LEAN_NUM_THREADS=1`. The OpenJPEG wrapper also runs the selected many-thread count,
  defaulting to the available CPU count; `--threads 1` measures serial once.
* The decode and pack clocks are inside the public image process. Two further **separate
  processes** time the real `decodeCodestream` and an instrumented native tile traversal.
  The latter measures the reduction check and header parse, native output allocation,
  Tier-2 (including PPM index), `Decode.centeredTile` (layout, checked Tier-1, dequantisation,
  DWT, precision retries and inverse MCT), and `NativeOutput.writeTile` (G.1 and placement).
  Its total includes loop overhead; stage/native compares it to the independent public
  codestream clock. Both passes check their native sample count against the public image.
  For finer attribution, sample the public process with a profiler. `--no-stages` omits
  both extra passes. `--lean-only` omits the reference processes.
* Each failed cell produces an error row; other cells still run. A failed run makes the
  driver's exit status nonzero. When OpenJPEG is unavailable its wrapper skips cleanly
  and the comparison driver can still measure Lean.

### 2026-11-26 serial workload check (8.1b1, production decoder at `ab81f99`)

On the aarch64 VM (eight available CPUs, OpenJPEG 2.5.3), the original 15 files completed
at reduction zero with both codecs. These are the unadjusted observations from one warm-up
and one measured process per cell, using `scripts/bench.sh --no-stages --runs 1 --files …`.
Other worktrees were building; the load varied across files. The measurements document the
workload and do not establish the M8 targets.

| File | Output pixels | Channels | Raster bytes | Lean ms | OpenJPEG ms | Lean peak KiB | OpenJPEG peak KiB |
|---|---:|---:|---:|---:|---:|---:|---:|
| p0_07.j2k | 4194304 | 3 | 12582912 | 3569.29 | 882.00 | 76816 | 57952 |
| p0_08.j2k | 1575936 | 3 | 4727808 | 1568.07 | 413.69 | 56336 | 29280 |
| p1_03.j2k | 1048576 | 4 | 4194304 | 696.51 | 156.63 | 44560 | 34896 |
| zoo1.jp2 | 10163412 | 3 | 30490236 | 3641.11 | 652.37 | 238560 | 188592 |
| Bretagne2.j2k | 5038848 | 3 | 15116544 | 3364.15 | 730.01 | 94304 | 68720 |
| kodak_2layers_lrcp.j2c | 3186688 | 3 | 9560064 | 4012.31 | 345.91 | 125056 | 50784 |
| 123.j2c | 3240000 | 1 | 3240000 | 1092.05 | 309.59 | 47200 | 21088 |
| movie_00000.j2k | 2073600 | 3 | 6220800 | 776.30 | 82.37 | 83984 | 29280 |
| _00042.j2k | 2073600 | 3 | 6220800 | 1924.64 | 85.94 | 82448 | 31840 |
| test_lossless.j2k | 1048576 | 1 | 1048576 | 351.09 | 97.16 | 19472 | 10336 |
| pacs.ge.j2k | 262144 | 1 | 262144 | 90.25 | 24.59 | 9744 | 6240 |
| buxI.j2k | 262144 | 1 | 262144 | 88.32 | 27.69 | 9744 | 6240 |
| issue208.jp2 | 1051658 | 4 | 4206632 | 1259.20 | 45.74 | 27664 | 23120 |
| issue559-eci-090-CIELab.jp2 | 89888 | 3 | 269664 | 77.51 | 29.80 | 8208 | 7504 |
| cthead1.j2k | 65536 | 1 | 65536 | 23.88 | 6.22 | 6672 | 5248 |

At reduction one, `cthead1.j2k` wrote 128 × 128 × 1 = 16,384 bytes with both executables.
The single timed processes took 6.75 ms / 6,160 KiB (Lean) and 2.93 ms / 5,296 KiB
(OpenJPEG). Requesting the large stream at reduction zero under default limits reported
`limit exceeded at decode: workSamples = 847560192 > 268435456` and exited 1.

The new large row is the SHA-256-pinned `pdf-jpx/issue19517-8.jpx` at reduction one.
The public image writer emitted 6,304 × 8,403 × 4 (RGB and alpha), or 52,972,512 pixels
and 211,890,048 raster bytes. Its first warm-up took 22,726.94 ms and peaked at
1,915,248 KiB. The next Lean process was killed by signal 9 under host memory pressure;
that invocation produced an error row. OpenJPEG completed the matching workload in
5,472.73 ms at 918,640 KiB; an earlier standalone invocation took 3,330.93 ms at
920,720 KiB. Repeating the full paired command with one timed run after warm-up gave:

| Codec | Reduce | Process ms | Peak KiB | Mpx/s | Decode ms | Pack ms |
|---|---:|---:|---:|---:|---:|---:|
| Lean | 1 | 21,829.48 | 1,915,232 | 2.43 | 20,413.54 | 1,342.27 |
| OpenJPEG 2.5.3 | 1 | 3,429.40 | 920,736 | 15.45 | | |

The serial ratio was **6.37×** on this shared VM. The subsequent solo task measures
uncontended performance after verified parallel decoding lands.

With five timed runs on `pacs.ge.j2k,cthead1.j2k`, the unadjusted public native medians
were 93.25 and 17.49 ms; the independent instrumented traversals took 105.11 and 17.44 ms.
Their centred tiles took 98.57 and 15.89 ms. The earlier wave-40 log recorded 72.7 and
13.1 ms for the same public native API. During this check the 1-minute load exceeded 13 on
the eight CPUs. The different clocks, file-output scope and machine load preclude a
decoder speedup claim.

The compiled profile used `perf record -e task-clock:u -F 499` with invocation-local
`LD_PRELOAD=/lib/aarch64-linux-gnu/libtinfo.so.6` for record and report. Before and after,
the public image passes used reduction zero, one colour channel and 262,144 / 65,536
8-bit output samples for those two files, six passes per file including warm-up. The
8-bit head image uses identity scaling in both runs; the signed 16-bit PACS image used
linear scaling in the old driver and OpenJPEG scaling in the current one. The old
driver also sampled a second native decode and the legacy staged decode (843 samples in
all, MQ step 126, sigProp column 70, DWT53 lift 57). Running the new driver with
`--lean-only --no-stages --files pacs.ge.j2k,cthead1.j2k --runs 5` sampled 321 events
across the fresh public processes and driver, including MQ step 57, MQ renormalisation 28,
DWT53 lift 22 and magRef column 20. Timing the checked stages separately removes the
legacy narrow traversal from the public-process profile.

### 2026-12-12 parallel tile and component reconstruction (8.3b)

The compiled decoder now runs `Decode.withTilesPar` and `TileDispatch.tilePar` through
`@[csimp]` replacements proved equal to the serial definitions. Tier-2 stays serial; up
to four tiles are read ahead and reconstructed as pure tasks, and up to four
tile-components of a tile are reconstructed at once. Placement is in tile order.
`Limits.tier1BatchSize` below four keeps the whole decoder serial.

Method: `Bench/Decode --one FILE R OUT` (public `JPEG2000.decode`, 8-bit interleave and
file output) in fresh processes under `/usr/bin/time`, pinned with `taskset -c 4-7`.
Other agents benchmarked on cores 0–3 at the same time (load average 4–8). `base` is the
decoder at `35b49de` (8.3a's batched Tier-1 included); `new` is this task. `t` is
`LEAN_NUM_THREADS`. Each cell is the median of three runs (issue19517-8: base one run per
cell at t=1; new t=4 is the median of four). All outputs were byte-identical across both
binaries and thread counts.

| Input (tiles × comps, reduce) | base t=1 | base t=4 | new t=1 | new t=4 | new t=4 vs base t=1 | Peak KiB base t=1 → new t=4 |
|---|---:|---:|---:|---:|---:|---:|
| issue19517-8.jpx (1 × 4, r1) | 21.49 s | — | 21.37 s | 12.1 s | 1.78× | 1,919,440 → 1,910,224 |
| zoo1.jp2 (1 × 3, r0) | 3.29 s | 2.74 s | 3.35 s | 2.26 s | 1.46× | 215,856 → 226,720 |
| Bretagne2.j2k (25 × 3, r0) | 3.05 s | 2.64 s | 2.73 s | 1.27 s | 2.40× | 89,104 → 136,960 |
| p0_07.j2k (256 × 3, r0) | 3.11 s | 3.17 s | 3.30 s | 1.49 s | 2.09× | 68,800 → 86,432 |

Read-ahead raises peak memory on multi-tile streams by the retained Tier-2 stores and
centred tiles of the window (Bretagne2 +54%, p0_07 +26%); single-tile peaks stay within
1–5%. The big case's user time was 20.9–22.4 s at t=4 against 19.4–21.5 s serial.

Some runs reported wall times of 462–1959 s with 19–25 s of user time (base t=4 on the
big case twice, zoo1 and p0_07 once each, new t=1 on the big case once). During one of
them `uptime` advanced 5 minutes while the wall clock advanced 77: the VM was paused.
These runs are excluded. Before trusting a large wall time, compare it with user time and
with `uptime`. A repeated check found no stall in 15 runs each of base and new at t=4 on
p0_08 and zoo1 with a 30 s limit.

### 2026-11-26 reversible decoder optimizations

Each change below was measured independently against `ab81f99` before integration.
Times include public `JPEG2000.decode` and in-memory 8-bit interleaving at reduction
zero. Both versions returned identical bytes for all three probes. These paired
measurements exclude file output and use elapsed milliseconds on a shared eight-core
machine. The complete-process benchmark above supplies the M8 comparison.

| Input | Raster bytes | Packed 5/3, base → change | Fused Tier-1 scan, base → change |
|---|---:|---:|---:|
| test_lossless.j2k | 1,048,576 | 350.65 → 336.85 | 324.89 → 307.85 |
| pacs.ge.j2k | 262,144 | 89.65 → 84.10 | 83.16 → 76.39 |
| cthead1.j2k | 65,536 | 16.30 → 15.80 | 15.19 → 14.70 |

The packed 5/3 loop at `b8a737f` carries the backing bytes and overflow flag
through F-5 and F-6. The entries are means of two nine-run medians per binary,
with a warm-up for each batch in A/B/B/A order on CPU 7. Corresponding inverse
5/3 stage medians fell 20.2%, 21.6% and 11.5%. On cthead1 the codestream-only
time rose from 15.0 to 15.7 ms. Under load the full-set end-to-end results moved
in both directions, even though all eight reversible DWT stage times fell.

The compact Tier-1 scan at `dd0620a` carries MQ state, flags, magnitudes and two
cursors through each stripe. All seven compiled specializations construct one
Tier-1 state on stripe return. Each binary ran 16 timed decodes in four batches
of four with warm-ups, in A/B/B/A then B/A/A/B order on CPU 3. The three public
medians fell 5.2%, 8.1% and 3.2%. CPU affinity restricted the timed process to a
core also available to other work. The individual trials do not measure the
combined decoder or establish the final single-thread or parallel targets.

### 2026-12-12 byte-backed Tier-1 buffers (task 8.2d2, measured, not landed)

Base `35b49de`. The prototype replaced the boxed `Array UInt32` flag words and
magnitudes with a one-field structure over a `ByteArray` (four little-endian bytes
per cell, represented as the bare `ByteArray` at run time). `fget`/`fset` kept their
`Nat` index and out-of-range semantics. After the `i < size` test they used
`uget`/`uset` at the `USize` offset `4i`, with a `Nat`-indexed fallback for buffers of
`2^32` bytes or more. Zero buffers were copied from a 32 KiB constant. The C3 boundary
lemmas (`fget_fset`, `fset_size`, `fget_zeros`, `zeros_size`) were proved in a scratch file for the
v2 wrapper, so the change was proof-compatible.

Timer: a scratch executable decoded every code-block of each file through
`Tier1.decodeCodeBlockSegs` seven times. Segment preparation stayed outside the clock.
The table gives the minimum ms with both binaries pinned to `taskset -c 2,3` and
alternated A/B/A/B. Checksums of all outputs were identical.

| file | blocks | base | v2: 4-byte `uset` | v4: byte-selective OR/AND |
|---|---:|---:|---:|---:|
| p0_07.j2k | 7680 | 1904–1942 | 2215–2260 | 2040–2079 |
| p0_08.j2k | 2523 | 858–909 | 970–1034 | 907–915 |
| zoo1.jp2 | 4125 | 1041–1104 | 1217 | 1093–1107 |
| Bretagne2.j2k | 18684 | 1186–1245 | 1344–1384 | 1237–1247 |
| 123.j2c | 949 | 561–592 | 650–666 | 590–602 |

End-to-end `bench --native-pass` (best of 3) gave p0_07 3055 → 3094 ms and p0_08
944 → 969 ms, within the noise on this shared machine. Every variant was slower, so
the code is unchanged.

Callgrind on 123.j2c, Tier-1 instructions per run: base 9.5 G, v2 12.5 G (+31 %),
v4 10.7 G (+12 %).

* Reads are cheap. Clang merges the four `uget` loads and shifts into one 32-bit
  `ldr`, as cheap as the boxed read (load plus unbox).
* Writes cost more. Each `ByteArray.uset` re-checks exclusivity, and a byte store may
  alias the reference count, so the count is reloaded and compared before every byte.
  A cell write is therefore four checked stores. A boxed `Array.set` of a scalar is
  one exclusivity check, one scalar test on the old element and one store.
* Writing only the bytes a mask touches (`fadd` of neighbour bits, VIS/REF marks, and
  `clearVis` as an AND on byte 1) recovered most of the loss. Magnitude updates and
  significance writes still change all four bytes.
* The compact layout halves the footprint, about 35 KB instead of 70 KB for a 64×64
  block, but that did not pay for the extra stores.
* Lean compiles a `Nat` literal of `2^32` or more as `lean_cstr_to_nat("…")` on every
  evaluation. Bounds such as `size < 4294967296` must be written as
  `size ≤ 4294967295`, so the literal fits `lean_unsigned_to_nat`.

A 4-byte store would need a core primitive that v4.36 lacks. Alternatives are a
`UInt16` or byte-plane layout for the flag words, so each update writes one byte,
or fusing the VIS clear into cleanup (8.2d3, which removes the `clearVisFrom` sweep
of about 9 % of Tier-1 instructions).

### 2026-12-12 VIS clearing fused into the cleanup pass (task 8.2d3)

Base `aa597ec`. The reference cleanup pass sweeps all `(w + 2)(h + 2)` flag words after
its scan to clear `VIS` (`clearVis`). The compiled decoder now runs `cleanupPassV` and
`cleanupPassMV` (`@[csimp] cleanupPass_eq_fused`, `cleanupPassM_eq_fused`). Each cleanup
step clears `VIS` on the coefficient it visits, and writes only if the bit was set. A
run-length column has no `VIS` bit set, so it writes nothing. Afterwards only the border
words are cleared (`clearBorder`, about `2(w + 2) + 2h` words). The equations hold for
every geometry, bit-plane and state, in every code-block style. That includes
vertically causal publishing, partial last stripes, the run-length prefix and any pass
count. The fused path requires stride `w + 2`, which both decoders build. Any other
geometry falls back to the reference expression. The C3 definitions and statements are
unchanged.

Timer: the same kind of scratch executable as 8.2d2. It decodes every code-block of a file
through `Tier1.decodeCodeBlockSegs` seven times per process. Segment preparation is
outside the clock. Both binaries ran pinned to `taskset -c 0,1`, in A/B/B/A then B/A/A/B
order. The table gives the median over the four processes of each process's median ms.
Outputs had the same checksum in all 40 processes. Several processes contained one VM
pause (wall time in minutes, CPU in seconds). The per-process median discards that run.
p0_07 is bimodal on this machine (about 1.92 s or 2.25 s in either binary).

| file | blocks | base | fused | change |
|---|---:|---:|---:|---:|
| p0_07.j2k | 7680 | 2093 | 2002 | −4.3 % |
| p0_08.j2k | 2523 | 886 | 877 | −1.0 % |
| zoo1.jp2 | 4125 | 1125 | 1088 | −3.3 % |
| Bretagne2.j2k | 18684 | 1265 | 1253 | −0.9 % |
| 123.j2c | 949 | 584 | 582 | −0.3 % |

An unproved prototype of the same loop, timed earlier under heavier load (load average
7–14), gave −7.5, −1.2, −2.9, −11.4 and −3.1 %.

Callgrind on 123.j2c, one Tier-1 run:

| | base | fused |
|---|---:|---:|
| total instructions | 9.65 G | 8.99 G (−6.9 %) |
| `clearVisFrom` sweep | 0.927 G | — |
| `clearVisStep` (border only) | — | 0.065 G |
| cleanup stripe loop | 0.937 G | 1.282 G |
| allocator (`lean_alloc_small_object_core`, `mi_free`) | 29.0 M | 29.0 M |

* The sweep was in place, so fusion saves no allocation. Allocation calls are identical.
* The savings are instructions, not wall time. The sweep was a branch-free sequential
  read-modify-write. The cleanup loop absorbs a third of its cost as extra tests and
  writes on visited coefficients. The wall-time gain is therefore small, 0–4 %.
* Memory traffic per cleanup pass drops from `(w + 2)(h + 2)` read-modify-writes to the
  visited words with `VIS` set, plus `2(w + 2) + 2h` border words.

## Historical baseline method (task 0.6)

### Machine

* aarch64, Linux 7.0.14 sandbox, 8 cores (nproc = 8), CPU vendor Apple, model name not
  exposed by the VM.
* `opj_decompress` from OpenJPEG 2.5.3 (Debian package `libopenjp2-tools`), threads set
  with `-threads N`.
* The other cores were not idle: another agent ran light Lean single-file checks in the same
  checkout during the measurement, so the timings carry some noise (the median of 5 runs
  damps it, it does not remove it). The multi-thread column is the most exposed.

### Original command

```
scripts/bench-openjpeg.sh            # Markdown table, median of 5 runs (+1 warm-up) per cell
scripts/bench-openjpeg.sh --runs 9   # more runs
scripts/bench-openjpeg.sh --csv      # CSV
```

For each file: one warm-up run, then N runs with 1 thread and with `nproc` threads; the
reported value is the median wall time of `opj_decompress -i FILE -o OUT -threads T`
(process start, parse, decode and output write, measured with `time.perf_counter`). The script
exits 0 with a message if `opj_decompress` is not installed. Run it on a quiet machine to
refresh the numbers; the file list comes from `corpus/manifest.json`.

### Baseline (OpenJPEG 2.5.3, wall time in ms)

"bits" is the bit depth with `u`nsigned or `s`igned. "out fmt" is the output format that
`opj_decompress` accepted (`.raw` is tried first, it is the cheapest writer; `.tif`, then
`.pgx` are the fallbacks; `p1_03.j2k` has subsampled components, which `.raw` rejects, so it
is written as `.pgx`, one file per component).

| file | Mpx | comps | bits | wavelet | tiles | layers | out fmt | 1-thread ms | 8-thread ms | Mpx/s (1 thread) | note |
|---|---|---|---|---|---|---|---|---|---|---|---|
| p0_07.j2k | 4.19 | 3 | 12s | 5-3 | 256 | 8 | raw | 824 | 428 | 5.1 |  |
| p0_08.j2k | 1.58 | 3 | 12s | 5-3 | 1 | 30 | raw | 402 | 87 | 3.9 |  |
| p1_03.j2k | 1.05 | 4 | 8u | 9-7 | 1 | 10 | pgx | 120 | 24 | 8.8 |  |
| zoo1.jp2 | 10.16 | 3 | 8u | 9-7 | 1 | 6 | raw | 648 | 274 | 15.7 |  |
| Bretagne2.j2k | 5.04 | 3 | 8u | 5-3 | 25 | 3 | raw | 720 | 223 | 7.0 |  |
| kodak_2layers_lrcp.j2c | 3.19 | 3 | 12u | 9-7 | 1 | 2 | raw | 349 | 124 | 9.1 |  |
| 123.j2c | 3.24 | 1 | 16u | 5-3 | 1 | 1 | raw | 267 | 58 | 12.1 |  |
| movie_00000.j2k | 2.07 | 3 | 8u | 5-3 | 1 | 1 | raw | 73 | 52 | 28.4 |  |
| _00042.j2k | 2.07 | 3 | 12u | 9-7 | 1 | 1 | raw | 77 | 60 | 27.0 |  |
| test_lossless.j2k | 1.05 | 1 | 12u | 5-3 | 1 | 1 | raw | 87 | 22 | 12.0 |  |
| pacs.ge.j2k | 0.26 | 1 | 16s | 5-3 | 1 | 16 | raw | 21 | 7 | 12.4 |  |
| buxI.j2k | 0.26 | 1 | 16u | 9-7 | 1 | 2 | raw | 17 | 6 | 15.2 |  |
| issue208.jp2 | 1.05 | 4 | 8u | 9-7 | 20 | 1 | raw | 47 | 65 | 22.1 |  |
| issue559-eci-090-CIELab.jp2 | 0.09 | 3 | 16u | 9-7 | 8 | 6 | raw | 22 | 18 | 4.1 |  |
| cthead1.j2k | 0.07 | 1 | 8u | 5-3 | 1 | 1 | raw | 4 | 3 | 17.5 |  |

### Derived targets

Single-thread budget = 2 x the single-thread median. This first version took the parallel target
to be the 8-thread median of OpenJPEG on the same machine, which is stricter than the reading of
Plan §6 used for M8 (see Purpose). The last column shows how much OpenJPEG
itself gains from 8 threads.

| file | OpenJPEG 1-thread ms | Target 1-thread ms (2x) | OpenJPEG 8-thread ms (parallel target: below) | OpenJPEG speed-up |
|---|---|---|---|---|
| p0_07.j2k | 824 | 1648 | 428 | 1.9x |
| p0_08.j2k | 402 | 804 | 87 | 4.6x |
| p1_03.j2k | 120 | 240 | 24 | 5.0x |
| zoo1.jp2 | 648 | 1296 | 274 | 2.4x |
| Bretagne2.j2k | 720 | 1440 | 223 | 3.2x |
| kodak_2layers_lrcp.j2c | 349 | 698 | 124 | 2.8x |
| 123.j2c | 267 | 534 | 58 | 4.6x |
| movie_00000.j2k | 73 | 146 | 52 | 1.4x |
| _00042.j2k | 77 | 154 | 60 | 1.3x |
| test_lossless.j2k | 87 | 174 | 22 | 4.0x |
| pacs.ge.j2k | 21 | 42 | 7 | 3.0x |
| buxI.j2k | 17 | 34 | 6 | 2.8x |
| issue208.jp2 | 47 | 94 | 65 | 0.7x |
| issue559-eci-090-CIELab.jp2 | 22 | 44 | 18 | 1.2x |
| cthead1.j2k | 4 | 8 | 3 | 1.3x |

### Caveats

* The wall time includes writing the output file (a temp directory, deleted afterwards) and
  process start-up. OpenJPEG has no decode-only flag. For small files (under about 1 Mpx,
  times of a few ms to 25 ms) start-up and writing are a large part of the time and the
  numbers are coarse; judge the targets mainly on the larger files.
* Our decoder will be measured the same way (whole process, a file output) so the ratio is
  fair, but any change of method must be applied to both sides and noted in History.
* No file is 20 Mpx or larger (largest: `zoo1.jp2`, 10.2 Mpx); behaviour on very large
  images is not covered.
* Multi-thread speed-up is small for files with a single small tile and few code-blocks
  (`movie_00000`, `_00042`, `cthead1`, `issue559-eci-090-CIELab`), and for `issue208.jp2` the
  8-thread run (65 ms) is slower than the 1-thread run (47 ms), probably thread
  start-up cost on a small image. A parallel target of "faster than OpenJPEG" is therefore
  measured per file against the better of the two OpenJPEG columns.
* Sandbox noise as noted above; the numbers are a baseline for orders of magnitude and
  ratios, not a precise benchmark. Re-run the script to reproduce.
* Every benchmark file decoded without error; no flags (reduced resolution, region) were
  used.

## History

(Empty. Later waves append dated entries: our decoder's numbers against these targets,
changes of method, re-baselines.)

### 2026-11-25: first decoder numbers (task 8.1, `scripts/bench.sh`, based on `e422128`)

Command: `scripts/bench.sh` (= `lake build bench && lake exe bench`, source `Bench/Decode.lean`).
Same aarch64 sandbox as above (8 cores, other agents building in parallel, so some noise).
Method: one warm-up, then 5 runs per file, median wall time (`IO.monoNanosNow`), one thread,
no output write, no process start-up. "decodeCodestream" = planes only; "decode" =
`JPEG2000.decode`; "interleaved8" = `Image.interleaved8` of that image; "total" = decode +
interleaved8; Mpx/s = Mpx / total. Stage columns come from a measurement-only replica of the
pipeline (`stagedDecode`: same stage functions, a clock around each call; Tier-2 includes the
header parse; "glue" = layout, allocation, tile placement). "sum/cs" is the stage sum over the
real `decodeCodestream` time (0.99-1.01 everywhere, so the split is faithful). The last column
divides our total by the OpenJPEG 1-thread time above (which also includes start-up and the
output write, so it slightly favours us); the 2x budget needs <= 2.00.

| file | Mpx | decodeCodestream ms | decode ms | interleaved8 ms | total ms | Mpx/s | Tier-2 ms | Tier-1 ms | dequant ms | DWT ms | MCT+DC ms | glue ms | sum/cs | OpenJPEG 1-thread ms | total / OpenJPEG |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| p0_07.j2k | 4.19 | 3905.6 | 3905.6 | 87.4 | 3992.9 | 1.0 | 56.9 | 2663.9 | 311.5 | 675.3 | 53.0 | 158.1 | 1.00 | 824 | 4.85 |
| p0_08.j2k | 1.58 | 1752.2 | 1731.7 | 32.4 | 1764.1 | 0.8 | 26.8 | 1280.6 | 120.2 | 254.6 | 21.6 | 59.1 | 1.01 | 402 | 4.39 |
| p1_03.j2k | 1.05 | 635.3 | 664.0 | 26.2 | 690.2 | 1.5 | 12.1 | 341.6 | 64.6 | 175.0 | 11.4 | 32.3 | 1.00 | 120 | 5.75 |
| zoo1.jp2 | 10.16 | 3122.8 | 3502.1 | 189.0 | 3691.1 | 2.7 | 13.0 | 1425.5 | 368.5 | 1059.5 | 66.0 | 181.7 | 1.00 | 648 | 5.70 |
| Bretagne2.j2k | 5.04 | 3153.8 | 3137.9 | 95.0 | 3232.9 | 1.5 | 36.5 | 1589.7 | 389.9 | 797.1 | 157.4 | 185.4 | 1.00 | 720 | 4.49 |
| kodak_2layers_lrcp.j2c | 3.19 | ERROR (tier1: more coding passes than 3K - 2 for K coded bit-planes) | | | | | | | | | | | | | |
| 123.j2c | 3.24 | 1088.6 | 1088.2 | 24.8 | 1113.1 | 2.9 | 2.3 | 788.5 | 77.8 | 168.7 | 13.4 | 38.2 | 1.00 | 267 | 4.17 |
| movie_00000.j2k | 2.07 | 545.8 | 544.6 | 38.2 | 582.8 | 3.5 | 1.0 | 57.2 | 24.6 | 322.9 | 63.8 | 72.7 | 0.99 | 73 | 7.98 |
| _00042.j2k | 2.07 | 616.4 | 615.3 | 41.0 | 656.3 | 3.1 | 2.7 | 37.9 | 13.1 | 423.5 | 65.7 | 71.1 | 1.00 | 77 | 8.52 |
| test_lossless.j2k | 1.05 | ERROR (tier1: more coding passes than 3K - 2 for K coded bit-planes) | | | | | | | | | | | | | |
| pacs.ge.j2k | 0.26 | 85.8 | 85.9 | 1.9 | 87.8 | 2.9 | 0.5 | 61.5 | 6.0 | 13.8 | 1.1 | 3.1 | 1.00 | 21 | 4.18 |
| buxI.j2k | 0.26 | 75.5 | 75.5 | 2.0 | 77.5 | 3.3 | 0.2 | 46.5 | 6.2 | 18.0 | 1.1 | 3.0 | 1.00 | 17 | 4.56 |
| issue208.jp2 | 1.05 | 432.3 | 433.1 | 25.7 | 458.8 | 2.2 | 4.6 | 30.6 | 18.5 | 293.4 | 36.8 | 49.7 | 1.00 | 47 | 9.76 |
| issue559-eci-090-CIELab.jp2 | 0.09 | 70.1 | 70.4 | 1.8 | 72.2 | 1.2 | 2.5 | 37.1 | 7.1 | 19.2 | 1.1 | 3.5 | 1.01 | 22 | 3.28 |
| cthead1.j2k | 0.07 | 15.1 | 15.0 | 0.5 | 15.4 | 4.5 | 0.1 | 8.9 | 1.6 | 3.4 | 0.3 | 0.8 | 1.00 | 4 | 3.86 |

Findings:

* Ratio vs OpenJPEG 1-thread is 3.3x to 9.8x (13 files decoded); none meets the 2x budget
  yet. Best: `issue559` 3.3x, `cthead1` 3.9x, `123.j2c` 4.2x; worst: `issue208.jp2` 9.8x,
  `_00042.j2k` 8.5x, `movie_00000.j2k` 8.0x (all dominated by the inverse DWT).
* Two benchmark files do not decode: `kodak_2layers_lrcp.j2c` and `test_lossless.j2k` fail
  with `malformed at tier1: more coding passes than 3K - 2 for K coded bit-planes` (a decoder
  defect or an over-strict check in `Tier1`, to be triaged; not a benchmark issue). They are
  reported as errors, not skipped silently.
* Where the time goes: Tier-1 is 40-70% on most files (p0_07 2.66 s of 3.99 s); the inverse
  DWT is 15-25% on lossy/large files and 55-75% on `movie_00000`, `_00042`, `issue208`
  (few coded bits, so Tier-1 is cheap there); dequantisation 3-10%; MCT + DC shift 1-4%
  (5% on Bretagne2); interleaving 2-3%; Tier-2 under 2% except the many-tile files; glue
  (allocation, tile blit) 3-5%.

Profile of the slowest file (`p0_07.j2k`, 4.2 Mpx, 256 tiles, 5-3, 3.9 s), sampled with
`gdb -p PID -batch -ex "thread apply all bt 12"` 60 times, 0.2 s apart, on the worker thread
(50 samples with Lean frames; leaf = innermost frame). By stage (any frame in the stack):
Tier-1 40, inverse DWT 13 (the 5-3 lifting in `DWT53`), dequantisation 5, other 2. Top-10
leaf frames (count of 50):

1. `Tier1.colRowsU` in `sigPropPass` (specialised): 7
2. `MQ.Dec.decode`: 7
3. `lean_dec_ref_cold` (runtime refcount drop): 5
4. `lean_alloc_small_object_core` (runtime allocation): 4
5. `Tier1.scanCols` in `scanStripes` in `sigPropPass`: 3
6. `Tier1.scanCols` in `scanStripes` in `magRefPass`: 3
7. `Tier1.colRowsU` in `cleanupPass`: 3
8. `MQ.renormLoop`: 3
9. `DWT53.storeCols`: 3 (with `DWT53.liftPass` 3 and `DWT53.storeRow` 2: the DWT row/column
   stores and lifting passes are 8 of 50 together)
10. `mi_free`: 3 (with `lean_free_object` 2)

Allocation and freeing (items 3, 4, 10 and `lean_free_object`) are 14 of 50 samples (28%):
the Tier-1 passes and the DWT allocate per column/row or box values in the hot loops. For
Phase 8 the first candidates are Tier-1 (sigProp/magRef/cleanup passes and the MQ decode,
allocation-free column loops), then the DWT column pass layout (store/lift), then the
dequantisation and tile blit. The sample is small (50 samples), so only the order of
magnitude is reliable.

### 2026-11-25: allocation-free MQ decisions (task 8.2a, based on `aeebe86`)

Command: `scripts/bench.sh --runs 3` before (at `aeebe86`) and after, same sandbox, other
agents building in parallel (load average 1.2-2.9, so +-3% noise). Method as in 8.1.

| file | Tier-1 ms before | Tier-1 ms after | Tier-1 speed-up | total ms before | total ms after | total / OpenJPEG before | total / OpenJPEG after |
|---|---|---|---|---|---|---|---|
| p0_07.j2k | 2492.7 | 2137.4 | 1.17x | 3729.5 | 3430.1 | 4.53 | 4.16 |
| p0_08.j2k | 1203.1 | 989.3 | 1.22x | 1688.6 | 1489.8 | 4.20 | 3.71 |
| p1_03.j2k | 331.2 | 305.2 | 1.09x | 668.2 | 644.1 | 5.57 | 5.37 |
| zoo1.jp2 | 1375.1 | 1158.5 | 1.19x | 3448.3 | 3288.1 | 5.32 | 5.07 |
| Bretagne2.j2k | 1539.0 | 1299.5 | 1.18x | 3152.7 | 2990.8 | 4.38 | 4.15 |
| kodak_2layers_lrcp.j2c | 717.9 | 603.3 | 1.19x | 1861.9 | 1771.3 | 5.33 | 5.08 |
| 123.j2c | 771.8 | 654.4 | 1.18x | 1112.0 | 985.4 | 4.16 | 3.69 |
| movie_00000.j2k | 55.5 | 47.7 | 1.16x | 574.3 | 571.9 | 7.87 | 7.83 |
| _00042.j2k | 37.0 | 32.0 | 1.16x | 640.9 | 664.2 | 8.32 | 8.63 |
| test_lossless.j2k | 240.5 | 207.1 | 1.16x | 345.8 | 305.1 | 3.97 | 3.51 |
| pacs.ge.j2k | 60.0 | 50.2 | 1.20x | 85.7 | 77.0 | 4.08 | 3.67 |
| buxI.j2k | 46.0 | 38.3 | 1.20x | 75.8 | 69.6 | 4.46 | 4.09 |
| issue208.jp2 | 29.7 | 25.9 | 1.15x | 446.3 | 450.1 | 9.50 | 9.58 |
| issue559-eci-090-CIELab.jp2 | 36.0 | 31.1 | 1.16x | 69.8 | 66.1 | 3.17 | 3.00 |
| cthead1.j2k | 8.8 | 7.2 | 1.22x | 15.5 | 13.8 | 3.87 | 3.45 |

What changed (`JPEG2000/MQ.lean`; proofs in `Spec/MQEquiv.lean`):

* `MQ.Dec.decode` allocated a fresh `Dec` on 4 of its 5 paths (the compiler only reused the
  record on one branch) plus a `Bool × Dec` pair per decision, and `RENORMD` updated the
  record once per shift. Now `decode` is an `@[inline]` wrapper `(d.step i).bit, d.step i`
  around `Dec.step`, which stores the decision in a new field `Dec.bit` (so the pair is
  built and destructured at every call site and the compiler removes it); `step` folds the
  five flowchart paths into scalar selections and calls `Dec.renormS`, which runs `RENORMD`
  (with `BYTEIN`, reading bytes only when `CT = 0`) on unboxed local registers as a C loop
  and ends with one in-place record update (registers, context byte, decision). The
  generated C of `step`/`renormS` has no allocation on any path (only the `reuseFailAlloc`
  fallbacks for a shared `Dec`), and the Tier-1 hot functions no longer allocate per
  decision. C2: `renormS_eq` (scalar loop = `renormLoop` on the updated record) and
  `step_eq_ref` (`step` = the path-by-path `stepRef`, i.e. the old `decode`); `decode_sim`
  is reproved through them with its statement unchanged; Tier-1 proofs (C3, Tier1Wire, C9)
  build unchanged.
* MQ throughput (`lake exe bench-mq`, same data as the 2.6 table below): 135.6 / 102.6 /
  80.8 / 72.8 M decisions/s at p(LPS) 0.02 / 0.1 / 0.3 / 0.5 and 180.2 M/s on T.88 H.2
  (2.6: 85.8 / 73.3 / 62.0 / 51.0 / 93.2). `lake exe tests`: Tier-1 fast throughput
  3.9 M coefficients/s, 43 M MQ decisions/s on dense 64x64 K=12 (3.4a: 3.1 M, 34 M).

Tried and reverted (measured slower): `@[inline]` on `step` (no gain, more code);
`clearVisFrom` writing only words with `VIS` set (+4% Tier-1, branch cost); passing the
Tier-1 state `St` through `colRows` instead of its three components (+8%: the compiler then
allocates per coefficient, as noted in 3.4a).

Where Tier-1 time still goes (callgrind on `pacs.ge.j2k`, instruction counts): the MQ
decoder is now ~1/3 of Tier-1; the rest is the pass loops (`scanCols`/`colRowsU`
specialisations), `clearVisFrom` (~11% of Tier-1: a full sweep of boxed `Array UInt32` per
bit-plane) and one `St` allocation + free per stripe column (`colRowsU` returns the state;
~7%). These are inherent to the current representation: flag words and magnitudes as boxed
`Array UInt32` with `Nat` indices (every `fset` checks ownership and drops the old element),
and the column loop returning a 3-field state. The next steps (larger, proof-affecting):
flags/magnitudes in a `ByteArray`-backed `UInt32` buffer with `USize` indices (the
`fget`/`fset` lemma interface in `Spec/Tier1Equiv/Basic.lean` is the seam), a fused
stripe loop (columns and rows in one tail-recursive function) so no state record is returned
per column, and clearing `VIS` inside the cleanup pass. Tier-1 is still 2.1 s of 3.4 s on
`p0_07`; the inverse DWT (outside this task) is the other large stage.

### 2026-12-12: per-stage timing inside the checked centred-tile stage (task 8.1c, based on `35b49de`)

Command: `taskset -c 0,1 scripts/bench.sh --stage-table --runs 3` (equivalently
`lake build bench && taskset -c 0,1 .lake/build/bin/bench --stage-table --runs 3`). The
benchmark was pinned to CPUs 0 and 1 of the eight-CPU aarch64 VM. Other agents were building
and benchmarking on the remaining cores at the same time, with a 1-minute load average between
3.3 and 5.9. Unpinned processes could also run on CPUs 0 and 1, so these are contended
numbers. `--modes serial,default` is the default.

Method. Each cell is one warm-up pair and three timed pairs of fresh processes, alternating
the public clock and the replica. The public clock is `bench --native-pass FILE R MODE`, which
times `JPEG2000.decodeCodestream`. The replica is `bench --stage-pass FILE R MODE`. The table
gives medians. `sum/public` divides the median stage sum by the median public time. Both passes
must return the same native sample count.

* **`serial`** uses `Limits.tier1BatchSize := 1` with `LEAN_NUM_THREADS=1`. Any batch size
  below four makes `Parallel.fold` use the serial `Array.foldlM`, so no task is spawned. This
  is the switch for disabling parallel Tier-1.
* **`default`** uses the default `Limits` (batch 16) and leaves `LEAN_NUM_THREADS` unset, so
  the Lean task pool uses its default size, limited to the two pinned CPUs.
* The replica in `Bench/Decode.lean` calls the production functions in the production order.
  The chain runs from `Decode.nativeFromHeader`/`withTiles` through `centeredTile` and
  `TileDispatch.tile`. From there it follows `ReversibleDispatch.tileComp`
  (`compactPlane?`/`narrow`, then `WideAssembly.tileComp` and `wideSource`) or
  `IrreversibleDispatch.component` (`compactBands`, `compactSpatial`, then the wide pair).
  These lead to `WideAssembly.visitDecoded` and `Parallel.fold`, then to
  `TileDispatch.sources` and `NativeOutput.writeTile`.
* `Parallel.fold` is expanded with the same `prepare`/`commit` closures, the same windows of
  `Parallel.width L` records, `Parallel.spawnPairs` and the same join before ordered placement.
* Serially, each record's Tier-1 `prepare` and its dequantising `commit` are clocked
  separately. In parallel, the Tier-1 column is the wall time from launching a window to
  joining it. Dequantisation is the ordered commit.
* Retries are counted by the stage that refused the compact precision: Tier-1 or range error,
  dequantisation saturation, lifting overflow, or a guard/allocation refusal. "Discarded
  compact" is the clocked time of compact attempts that were then retried.
* "layout+alloc" covers `Layout.ofHeader`, the tile work check, compact or wide component
  plane allocation and `allocOutput`. "parse+T2" is the header parse plus Tier-2 (PPM index,
  header streams and `decodeWithStream`). "G.1+place" is `writeTile`, which performs the DC
  shift, clamping and placement.
* Each timed call passes the uniquely held destination as the sole owned argument of a
  `@[noinline]` clock. The second clock read is inside the branch on the result.

| file | mode | T1 windows | parse+T2 ms | layout+alloc ms | Tier-1 ms | dequant ms | DWT 5/3 ms | DWT 9/7 ms | MCT ms | G.1+place ms | stage sum ms | public ms | sum/public | top stage |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| p0_07.j2k | serial | 0 | 47.38 | 85.16 | 1844.77 | 278.00 | 507.21 | 0.00 | 0.02 | 116.17 | 2881.47 | 2895.03 | 0.995 | Tier-1 64% |
| p0_07.j2k | default | 0 | 50.33 | 94.12 | 1935.38 | 289.70 | 535.53 | 0.00 | 0.03 | 123.69 | 3031.79 | 3027.95 | 1.001 | Tier-1 64% |
| p0_08.j2k | serial | 0 | 27.36 | 32.85 | 927.80 | 114.82 | 211.27 | 0.00 | 0.00 | 49.25 | 1363.78 | 1345.29 | 1.014 | Tier-1 68% |
| p0_08.j2k | default | 165 | 28.78 | 37.64 | 547.99 | 114.52 | 209.09 | 0.00 | 0.00 | 49.74 | 984.21 | 1002.79 | 0.981 | Tier-1 56% |
| p1_03.j2k | serial | 0 | 12.12 | 17.28 | 274.24 | 62.64 | 11.50 | 158.14 | 0.00 | 26.50 | 562.46 | 569.01 | 0.988 | Tier-1 49% |
| p1_03.j2k | default | 166 | 11.53 | 17.16 | 234.73 | 61.92 | 11.04 | 154.33 | 0.00 | 26.72 | 513.14 | 526.55 | 0.975 | Tier-1 46% |
| zoo1.jp2 | serial | 0 | 12.46 | 105.47 | 1043.27 | 346.17 | 0.00 | 1035.51 | 0.00 | 161.58 | 2698.34 | 2783.81 | 0.969 | Tier-1 39% |
| zoo1.jp2 | default | 268 | 12.77 | 105.20 | 730.66 | 345.83 | 0.00 | 1032.64 | 0.00 | 157.95 | 2401.27 | 2491.16 | 0.964 | DWT 9/7 43% |
| Bretagne2.j2k | serial | 0 | 35.85 | 109.37 | 1213.89 | 376.29 | 657.04 | 0.00 | 271.81 | 153.12 | 2806.34 | 2841.04 | 0.988 | Tier-1 43% |
| Bretagne2.j2k | default | 3168 | 37.42 | 103.35 | 1364.58 | 394.10 | 664.58 | 0.00 | 265.66 | 150.59 | 2996.16 | 3041.30 | 0.985 | Tier-1 46% |
| kodak_2layers_lrcp.j2c | serial | 0 | 16.99 | 69.82 | 576.16 | 221.90 | 0.00 | 698.45 | 2034.75 | 94.13 | 3754.79 | 3735.02 | 1.005 | MCT 54% |
| kodak_2layers_lrcp.j2c | default | 705 | 14.92 | 71.84 | 412.95 | 207.98 | 0.00 | 642.51 | 1930.40 | 94.52 | 3382.26 | 3404.92 | 0.993 | MCT 57% |
| 123.j2c | serial | 0 | 2.75 | 21.21 | 562.25 | 74.42 | 138.78 | 0.00 | 0.00 | 33.55 | 833.45 | 852.30 | 0.978 | Tier-1 67% |
| 123.j2c | default | 63 | 2.28 | 21.47 | 376.41 | 73.52 | 137.07 | 0.00 | 0.00 | 33.48 | 642.39 | 637.86 | 1.007 | Tier-1 59% |
| movie_00000.j2k | serial | 0 | 1.00 | 46.13 | 45.84 | 24.01 | 262.21 | 0.00 | 108.28 | 61.45 | 548.34 | 543.13 | 1.010 | DWT 5/3 48% |
| movie_00000.j2k | default | 126 | 1.01 | 41.96 | 46.60 | 23.08 | 262.44 | 0.00 | 108.31 | 62.36 | 545.05 | 547.49 | 0.996 | DWT 5/3 48% |
| _00042.j2k | serial | 0 | 2.71 | 50.27 | 30.02 | 13.15 | 0.00 | 457.73 | 1095.99 | 63.93 | 1703.54 | 1719.40 | 0.991 | MCT 64% |
| _00042.j2k | default | 507 | 2.66 | 45.98 | 47.29 | 14.53 | 0.00 | 432.31 | 1089.35 | 69.06 | 1693.55 | 1695.11 | 0.999 | MCT 64% |
| test_lossless.j2k | serial | 0 | 0.80 | 7.05 | 178.90 | 23.69 | 44.52 | 0.00 | 0.00 | 10.18 | 267.11 | 276.00 | 0.968 | Tier-1 67% |
| test_lossless.j2k | default | 18 | 0.55 | 6.71 | 127.28 | 25.37 | 43.56 | 0.00 | 0.00 | 10.27 | 213.98 | 215.06 | 0.995 | Tier-1 59% |
| pacs.ge.j2k | serial | 0 | 0.54 | 1.87 | 42.88 | 5.83 | 11.16 | 0.00 | 0.00 | 2.53 | 64.73 | 66.75 | 0.970 | Tier-1 66% |
| pacs.ge.j2k | default | 6 | 0.49 | 1.91 | 31.78 | 5.92 | 10.67 | 0.00 | 0.00 | 2.60 | 53.43 | 52.24 | 1.023 | Tier-1 59% |
| buxI.j2k | serial | 0 | 0.21 | 2.03 | 32.88 | 5.96 | 0.00 | 16.88 | 0.00 | 2.60 | 60.54 | 61.23 | 0.989 | Tier-1 54% |
| buxI.j2k | default | 6 | 0.21 | 1.94 | 27.56 | 6.04 | 0.00 | 16.98 | 0.00 | 2.55 | 54.90 | 57.75 | 0.951 | Tier-1 50% |
| issue208.jp2 | serial | 0 | 4.01 | 26.57 | 24.22 | 17.31 | 0.00 | 272.72 | 593.37 | 38.38 | 974.09 | 980.20 | 0.994 | MCT 61% |
| issue208.jp2 | default | 420 | 4.09 | 26.36 | 39.10 | 17.88 | 0.00 | 275.67 | 602.07 | 39.11 | 1001.14 | 1017.56 | 0.984 | MCT 60% |
| issue559-eci-090-CIELab.jp2 | serial | 0 | 2.36 | 2.12 | 27.74 | 6.78 | 0.00 | 18.80 | 0.00 | 2.68 | 60.55 | 60.80 | 0.996 | Tier-1 46% |
| issue559-eci-090-CIELab.jp2 | default | 54 | 2.41 | 1.81 | 29.09 | 6.84 | 0.00 | 18.34 | 0.00 | 2.62 | 61.42 | 61.61 | 0.997 | Tier-1 47% |
| cthead1.j2k | serial | 0 | 0.08 | 0.48 | 6.50 | 1.50 | 2.82 | 0.00 | 0.00 | 0.64 | 11.93 | 11.91 | 1.002 | Tier-1 54% |
| cthead1.j2k | default | 3 | 0.10 | 0.59 | 6.96 | 1.55 | 2.71 | 0.00 | 0.00 | 0.65 | 12.67 | 12.47 | 1.016 | Tier-1 55% |
| issue19517-8.jpx | serial | 0 | 1262.34 | 1463.94 | 1474.25 | 1697.57 | 9838.70 | 0.00 | 0.00 | 2037.69 | 17774.48 | 17722.96 | 1.003 | DWT 5/3 55% |
| issue19517-8.jpx | default | 3340 | 1213.23 | 1363.64 | 1087.69 | 1627.88 | 9693.80 | 0.00 | 0.00 | 1999.34 | 16985.59 | 17041.13 | 0.997 | DWT 5/3 57% |

All 32 cells decoded. All 16 streams stayed on the compact path: 0 wide retries in every cell,
no wide Tier-1 blocks, no discarded compact time and no wide or lazy MCT tile. The compact
code-block counts range from 25 (`cthead1`) to 22,177 (`issue19517-8` at reduction 1). The
full table, with component, retry and block counts and the replica wall time, is printed by
the command above.

Reconciliation. 28 of 32 cells are within ±3 % of the public clock. Every cell is within ±5 %
(0.951–1.023). The four outside ±3 % are `zoo1` serial (0.969) and default (0.964),
`test_lossless` serial (0.968) and `buxI` default (0.951). On those cells the replica was
faster than the separately clocked public process, so the gap is process-to-process noise
under contention, not missing stages. The replica's own wall time exceeds its stage sum by at
most 0.4 %, so per-block clocks and untimed glue are negligible.

Top stage per file:

* **Tier-1** dominates 11 files: `p0_07` 64 %, `p0_08` 68 %/56 %, `p1_03` 49 %, `zoo1`
  (serial) 39 %, `Bretagne2` 43 %, `123` 67 %, `test_lossless` 67 %, `pacs.ge` 66 %, `buxI`
  54 %, `issue559` 46 % and `cthead1` 54 %.
* **MCT** dominates `_00042` (64 %, 1.09 s), `issue208` (61 %, 0.59 s) and `kodak` (54 %,
  2.0 s). All three are irreversible ICT files. The checked compact ICT
  (`IrreversibleDispatch.compactICT` and `pack`, using `Source.get?` per sample) now costs
  more than the 9/7 DWT. The 8.1 table measured 66 ms of MCT+DC on `_00042` for the old
  narrow path.
* **DWT 5/3** dominates `movie_00000` (48 %) and `issue19517-8` at reduction 1 (55 %/57 %,
  9.8 s of 17.7 s).
* **DWT 9/7** dominates `zoo1` in default mode (43 %), where parallel Tier-1 drops below it.
* Parallel Tier-1 on two CPUs reduced Tier-1 time by 41 % on `p0_08`, 33 % on `123`, 29 %
  on `test_lossless`, 26 % on `pacs.ge`, 30 % on `zoo1`, 28 % on `kodak` and 26 % on
  `issue19517-8`.
* `p0_07` has 256 small tiles and no band with four records, so it opens no window.
* On files with few blocks per band, the default mode is slower: `issue208` (+61 % Tier-1),
  `_00042` (+58 %) and `Bretagne2` (+12 %). Task spawn and join cost more than they save
  there.
* Dequantisation is 1–14 % of the stage sum, the RCT 10–20 % on the reversible colour
  files, and G.1 with placement 2–12 %.

## MQ decoder throughput

Task 2.6, 2026-11-25, on top of `182e722` (phase-1-headers), same machine as above
(aarch64 sandbox, 8 cores, other agents building in parallel: expect some noise).
Command: `lake build bench-mq && lake exe bench-mq` (source `Bench/MQ.lean`; the target is
not in the default build).

Method: the input is produced by the reference encoder `Encode.MQ.encodeAll`, never random
bytes (random bytes soon hit a marker and the decoder stops consuming input). Four data sets
of random decisions over the 19 Tier-1 contexts in their T.800 Table D.7 initial states,
`p(LPS)` ∈ {0.02, 0.1, 0.3, 0.5}, in segments of 16 384 decisions (about one 64×64
code-block), at most 1 MB of coded bytes or 8 M decisions per set (2.68 MB in total); and
the T.88 H.2 vector (30 bytes, 256 decisions) repeated 20 000 times with one `Dec.init` per
copy, which shows the per-segment overhead. The fast decoder (`JPEG2000.MQ.Dec.decode` in a
tail-recursive loop, one `Dec.init` per segment) decodes each set 5 times; the table gives
the median. Every run checks the number of `1` decisions against the generated data. The
last two rows compare the flowchart spec `Spec.MQ.decodeAll` (lists and `Nat`; its `byteAt`
is linear in the position, so it degrades on long segments) with the fast decoder's list
API on one 20 000-decision segment. MB = 10^6 coded bytes.

| data | decisions | coded bytes | bits/decision | ms | M decisions/s | MB/s |
|---|---|---|---|---|---|---|
| fast, p(LPS) 0.02, 19 ctx | 8011776 | 213665 | 0.21 | 93.3 | 85.8 | 2.3 |
| fast, p(LPS) 0.1, 19 ctx | 8011776 | 538438 | 0.54 | 109.4 | 73.3 | 4.9 |
| fast, p(LPS) 0.3, 19 ctx | 8011776 | 926654 | 0.93 | 129.2 | 62.0 | 7.2 |
| fast, p(LPS) 0.5, 19 ctx | 7634944 | 1001640 | 1.05 | 149.7 | 51.0 | 6.7 |
| fast, T.88 H.2 x 20000 (init per segment) | 5120000 | 600000 | 0.94 | 54.9 | 93.2 | 10.9 |
| spec `Spec.MQ.decodeAll`, p(LPS) 0.1, 1 segment | 20000 | 1307 | 0.52 | 4.2 | 4.8 | 0.3 |
| fast list API `MQ.decodeAll`, same segment | 20000 | 1307 | 0.52 | 0.4 | 45.2 | 3.0 |

Reading: the fast decoder runs at 51–86 M decisions/s on realistic skewed data (the slower
rows have more LPS and renormalisation work per decision), about 15–18× the spec decoder on
a small segment (the spec gets relatively slower as segments grow). The MB/s figures are
low because skewed data packs many decisions per byte; decisions/s is the figure that
matters for Tier-1. The reference encoder generates data at about 7 M decisions/s. The
10^6-case random round-trip run (`JPEG2000_MQ_ROUNDTRIPS=1000000 lake exe tests`, suite
`mq-roundtrip`: encoder → spec and fast decoders, 113 M decisions) takes about 46 s.

### 2026-12-12 inverse 9/7 line loops (8.2b2, based on `35b49de`)

Profile (callgrind, `bench --one`, one process, before the change): the checked inverse 9/7
was 27% of all instructions on `_00042.j2k` (lifting passes 66% of that, packed scratch
load/store loops 34%); each lifting update cost about 220 instructions because every cell
access is four packed byte accesses. The other large cost on both 9/7 files is outside the
DWT: the compact ICT (`IrreversibleDispatch.compactICT`, `WideICT.red/green/blue`) evaluates
the decimal G.3 rows with arbitrary-precision `Int` products, which put GMP allocation,
`malloc` and `free` at about 40% of the instructions on `_00042.j2k` and `issue208.jp2`.
`Plane.zero` (byte pushes) adds another 4%.

Change: `DWT97.idwt97Fast` now runs `levelLines`. Each row and each column of a level is
loaded straight from the Mallat plane (de-interleaving the halves) into an unboxed
`Vector Int32` line, lifted by `kernel97` (scaling and four lifting passes with one access
per read or write, same checked `Int64` arithmetic and overflow flag) and stored back. The
packed scratch buffer and its copies are gone from the 9/7 path. `Spec.DWTPlane.levelLines_sim`
proves the result equal at every cell, flag included, to the reference loops on which the
C8/C9 proofs are stated; the fallback to the exact `Rat` specification is unchanged.

A/B on CPU 4–5 (`taskset -c 4,5`, `LEAN_NUM_THREADS=1`), base `35b49de` vs this change, each
batch one warm-up and five timed processes, A/B/B/A then B/A/A/B, mean of the four batch
medians. Decode = public `JPEG2000.decode`; centred tile = `--stage-pass` total of
`Decode.centeredTile` (Tier-1, dequantisation, DWT, MCT). All output rasters byte-identical.

| Input | Decode ms, base → change | Centred tile ms, base → change |
|---|---:|---:|
| _00042.j2k (12-bit 9/7) | 1604.4 → 1380.0 (−14.0%) | 1524.8 → 1298.6 (−14.8%) |
| issue208.jp2 (8-bit 9/7, 20 tiles) | 1001.6 → 853.7 (−14.8%) | 945.6 → 796.7 (−15.7%) |
| movie_00000.j2k (5/3, unaffected) | 533.2 → 553.5 (noise) | 449.5 → 459.2 (noise) |

The isolated checked inverse 9/7 on a random 1920 × 1080 plane, 5 levels (min of nine runs,
four interleaved runs per binary) fell from 132.7–136.1 ms to 58.8–60.5 ms (2.26×). Its
instruction count (callgrind, net of the plane generator) fell from 4.82 G to about 2.0 G.

### 2026-12-12 fixed-width compact ICT (8.2e, based on `aa597ec`)

Cause: `IrreversibleDispatch.compactICT` evaluates the decimal G.3 rows (`WideICT.red/green/
blue`, numerators over 100000) in `Int`. With 12-bit inputs at F = 14 the products exceed
the small-integer range, so every sample allocated GMP integers; each input was also read
through the boxed `NativeOutput.Source.get?` path, and the three channels were filled by three
closure-driven `packRows` passes.

Change: `compactICTFast` makes one fused backwards pass (`ictRows`) over the three compact
planes with direct `Plane.get` reads (bounds from the equal component areas) and the `Int64`
rows `WideICT.red64/green64/blue64` (bias-then-divide rounding, `roundRow64`). On `Int32`
inputs each numerator stays below 2^50, so `red64_toInt`, `green64_toInt`, `blue64_toInt`
prove them equal to the `Int` rows for every input. `IrreversibleDispatch.compactICT_eq_fast`
(`@[csimp]`) proves `compactICT = compactICTFast` for all inputs, the Int32-overflow `none`
(which sends the tile to the wide ICT) included; unequal areas, never produced by `ict`, fall
back to the reference. C8/C9 statements unchanged. The generated C of `ictRows` has no
`lean_int_*` calls: only `Int64` arithmetic and byte loads/stores.

Public `decodeCodestream` (`bench --native-pass FILE 0 serial`, `LEAN_NUM_THREADS=1`,
`taskset -c 4,5`), base `aa597ec` vs change, A/B/B/A × 3 (six runs each, median; one base
kodak run with wall 1001 s vs 3.2 s CPU discarded as a VM pause). All rasters byte-identical
(`bench --one`).

| Input | Decode ms, base → change | MCT stage ms (`--stage-pass`), base → change |
|---|---:|---:|
| _00042.j2k (12-bit 9/7) | 1421 → 394 (−72%) | 2716 → 35 |
| issue208.jp2 (8-bit 9/7, 20 tiles) | 898 → 266 (−70%) | 748 → 17 |
| kodak_2layers_lrcp.j2c (12-bit 9/7) | 3233 → 1331 (−59%) | 2549 → 53 |

(The base MCT stage figures come from a single `--stage-pass` taken while other agents loaded
the machine; the decode column is the controlled A/B.) After the change the MCT is 3–9 % of
the centred tile; on these files the inverse 9/7 (35–50 %) and Tier-1 (kodak 42 %) lead.

### 2026-12-12 adaptive Tier-1 window (8.3c, based on `aa597ec`)

Problem (8.1c): parallel Tier-1 made few-block bands slower (`issue208` +61 %, `_00042` +58 %
Tier-1 time). A per-band log of the stage replica (serial and default mode, one process each,
CPUs 6–7) showed two causes. Many bands hold four or more records of which none is coded
(375 of 525 bands on `_00042`, 248 on `issue208`); they cost 0.6 ms serially and 9 ms with
windows. Bands with a few small blocks (0.05–0.8 ms of work per block, 50–3500 codeword bytes
per block) do not repay waking the workers and joining the window on this VM.

Rule: `Parallel.worthSpawning` opens Tier-1 windows on a band only when it holds at least
`spawnMinBlocks` = 4 coded records (passes on a non-empty rectangle) carrying at least
`spawnMinBytes` = 8192 codeword bytes. Serial Tier-1 cost is 220–790 ns per codeword byte
across the set, so 8 KiB is about 2–6 ms of band work. The threshold was chosen by replaying
the per-band logs of nine streams (`_00042`, `issue208`, `Bretagne2`, `kodak`, `p0_08`, `123`,
`test_lossless`, `zoo1`, `issue19517-8` r1) over minimum counts 2–16 and byte thresholds
1–128 KiB. At 8 KiB every stream was within 1.3 % of its per-band best (kodak 777.6 vs 767.6 ms). Higher thresholds
lose on `issue19517-8` (16 KiB +30 ms, 64 KiB +224 ms of Tier-1) and `p0_08`. Lower ones
lose on `kodak` (2 KiB +18 ms). Batching small blocks into larger tasks was not needed:
after the rule, the remaining windows are on large bands, where pairs already work.

`WideAssembly.visitDecoded` calls `Parallel.foldWhen (Parallel.worthSpawning bo.blocks)`.
`foldWhen_eq` proves it equal to the serial fold for both decisions. `foldWhen_true` shows
the parallel branch is exactly `fold`, so `window_resources` and `worker_window` still describe
every spawned window. `visitDecoded_eq`, `fold_eq` and `decodeCodestream_eq_serial` keep their
statements. `Limits.tier1BatchSize < 4` still forces fully serial decoding. The bench replica
(`foldBand`) applies the same rule.

Measurements, A/B/B/A on `taskset -c 6,7` at default threads, base `aa597ec` against this
change. Other agents' compilers ran on the same cores (load average 6–14). Every output raster
was byte-identical across the two binaries (`--one` on all files below).

Tier-1 column of `bench --stage-pass FILE R default` (median of 4 per binary):

| file | windows base → new | Tier-1 ms base → new |
|---|---:|---:|
| _00042.j2k | 507 → 0 | 82.4 → 33.5 (−59 %) |
| issue208.jp2 | 420 → 0 | 50.3 → 32.4 (−36 %) |
| Bretagne2.j2k | 3168 → 0 | 1462.3 → 1268.0 (−13 %) |
| kodak_2layers_lrcp.j2c | 705 → 87 | 574.1 → 508.9 (−11 %) |
| p0_08.j2k | 165 → 162 | 532.4 → 522.7 (−2 %) |
| p0_07.j2k | 0 → 0 | 1927.5 → 1927.9 (0 %) |
| zoo1.jp2 | 268 → 262 | 715.5 → 751.1; second batch of 6/5: 724.9 → 790.1 (noise, see below) |

Public `decodeCodestream` (`bench --native-pass FILE R default`, median of 6 per binary):

| file | base ms | new ms |
|---|---:|---:|
| _00042.j2k | 1490.2 | 1502.9 (+0.8 %) |
| issue208.jp2 | 578.4 | 572.5 (−1.0 %) |
| Bretagne2.j2k | 1751.7 | 1738.1 (−0.8 %) |
| p0_07.j2k | 1744.8 | 1775.0 (+1.7 %) |
| zoo1.jp2 | 1551.2 | 1540.4 (−0.7 %) |
| p0_08.j2k | 754.9 | 760.3 (+0.7 %) |
| kodak_2layers_lrcp.j2c | 3033.3 | 3426.9 (two disturbed runs per binary; first three 2967–3026 vs 2864–3023) |
| issue19517-8.jpx r1 (A/B/B/A once) | 11514 / 16161 | 11516 / 11607 |

The public times do not change beyond noise. On these files Tier-1 is small (`_00042`,
`issue208`: 30–50 ms of 0.6–1.5 s, dominated by the checked ICT, task 8.2e). Otherwise 8.3b
already keeps both CPUs busy with concurrent tiles and components. The removed overhead is
real at the stage level, but it is not a wall-time win on two cores.
Only 6 small bands of `zoo1` change decision. Its stage replay predicts no change (1304.4 →
1304.3 ms), and the individual runs overlap (base 689–915, new 724–950 ms), so the zoo1
difference is attributed to contention. Repeated stage runs of `issue19517-8` were discarded:
realtime advanced 990–1374 s against 2–25 s of `/proc/uptime` (VM pauses). The in-process
monotonic clocks above did not show those pauses.

### 2026-12-12 Tier-2 body reads and tile placement (8.2c, based on `aa597ec`)

Profile. `issue19517-8.jpx` is one 12608 × 16806 tile, four components, six resolutions,
one layer, LRCP, 64 × 64 code-blocks and the maximal precinct (2^15): each resolution is a
single precinct, so one packet carries every code-block of a band (up to ~13,000; 207k in
all). Tier-2 must parse all 24 packets at any reduction. Callgrind on `bench --native-pass`
at reduction 2 (`aa597ec`, 149 G instructions): inverse 5/3 lifting and its load/store loops
~55 %; `Plane.zero` (`pushZeros` + `lean_byte_array_push`) ~10 %; Tier-2 array copies
(`lean_copy_expand_array`, `lean_del_core`, `dec_ref`) ~12 %; dequantisation's per-cell
`Plane.get?` ~6 %; Tier-1 the rest. A second run restricted to
`NativeOutput.writeComponent` split placement into `Assemble.blitRow` 64 % and the G.1
`MCT.dcShiftClampRev` 36 %.

Causes and changes (both are `@[csimp]` swaps; every statement the proofs use is unchanged):

* `Tier2.Packet.readBody` updated a code-block with `{ bs with blocks := bs.blocks.set … }`
  while `bs` was still stored in the band array, so every contribution copied the band's whole
  code-block array — quadratic in the code-blocks of a precinct-band (≈ 2·10^9 element copies
  on this file). `readBodyFast` takes the band out of the array first (`updateBlock`,
  `updateBlock_eq`), so the update is in place; `readBody_eq_fast` proves the functions equal.
* `Assemble.blitRow` placed each cell with four checked byte stores and `Nat` index
  arithmetic. `blitRowFast` performs one `ByteArray.copySlice` per row when the run lies inside
  both planes (always, after `blit`'s fit check), in place on the uniquely held output;
  `blitRow_eq_fast` proves it equal byte for byte (otherwise it falls back to `blitRow`).

Stage replica (`bench --stage-pass FILE 2 serial`, single runs, CPUs 2–3): parse+Tier-2
1277 → 193 ms; G.1+place 516 → 231 ms.

Public decode, A/B/B/A × 3 (`taskset -c 2,3`, `LEAN_NUM_THREADS=1`, `bench --native-pass FILE
R serial`, i.e. `decodeCodestream`; runs with wall ≫ CPU time (VM pauses) discarded; medians
of the remaining runs). Output rasters (`bench --one`) byte-identical at reductions 1 and 2
(52,978,868 and 211,890,100 bytes).

| Input | base `aa597ec` | 8.2c | change | OpenJPEG 1 thread (CPU s, same pinning) |
|---|---:|---:|---:|---:|
| issue19517-8 r2 | 5.55 s (n=6) | 4.20 s (n=5) | −24 % | 0.61 s |
| issue19517-8 r1 | 17.71 s (n=6) | 15.86 s (n=3) | −10 % | 3.25 s |
| p0_07 r0 (256 tiles) | 2.82 s | 2.81 s | −0.4 % | |
| Bretagne2 r0 | 2.60 s | 2.52 s | −3 % | |
| kodak_2layers_lrcp r0 | 3.04 s | 2.98 s | −2 % | |

Remaining gap on this file (outside 8.2c's files): the inverse 5/3 (now ~60 % of r2);
`Plane.zero`'s byte-by-byte `pushZeros` fill for every output and tile-component plane
(~13 % of r2 instructions after this change, `Bytes.lean`); dequantisation reading code-block
cells through `Plane.get?` (`Quant.lean`); the G.1 map in `MCT.dcShiftClampRev`. Tier-2 is now
~4 % of r2 (tag-tree walks with `Nat` arithmetic dominate it). Tier-2 still parses the packets
of discarded resolutions at a reduction; skipping them (LRCP/RLCP with no later packets of
kept resolutions) would change which malformed streams are rejected and needs a Decisions
entry.

### 2026-12-23 large-plane costs and inverse 5/3 kernel (8.2f + 8.2g, at `8635770`)

`LEAN_NUM_THREADS=1 python3 -I scripts/bench-decode.py compare --runs 3 --no-stages`: whole-process
time, one warm-up, one thread each. Load average fell from 3.9 to 2.0 on 8 CPUs during the run, so
these are indicative; 8.1b2 records the uncontended numbers.

| file | r | codec | threads | width | height | channels | pixels | raster bytes | process ms | peak KiB | Mpx/s | decode ms | pack ms | Lean/OpenJPEG | status |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| p0_07.j2k | 0 | Lean | 1 | 2048 | 2048 | 3 | 4194304 | 12582912 | 2105.16 | 81440 | 1.99 | 2015.15 | 85.07 |  | ok |
| p0_07.j2k | 0 | OpenJPEG | 1 | 2048 | 2048 | 3 | 4194304 | 12582912 | 856.48 | 58000 | 4.90 |  |  | 2.46 | ok |
| p0_08.j2k | 0 | Lean | 1 | 513 | 3072 | 3 | 1575936 | 4727808 | 972.47 | 65056 | 1.62 | 936.77 | 31.97 |  | ok |
| p0_08.j2k | 0 | OpenJPEG | 1 | 513 | 3072 | 3 | 1575936 | 4727808 | 398.91 | 29328 | 3.95 |  |  | 2.44 | ok |
| p1_03.j2k | 0 | Lean | 1 | 1024 | 1024 | 4 | 1048576 | 4194304 | 430.71 | 45600 | 2.43 | 401.37 | 25.58 |  | ok |
| p1_03.j2k | 0 | OpenJPEG | 1 | 1024 | 1024 | 4 | 1048576 | 4194304 | 143.91 | 35488 | 7.29 |  |  | 2.99 | ok |
| zoo1.jp2 | 0 | Lean | 1 | 3906 | 2602 | 3 | 10163412 | 30490236 | 2020.53 | 235264 | 5.03 | 1816.37 | 196.24 |  | ok |
| zoo1.jp2 | 0 | OpenJPEG | 1 | 3906 | 2602 | 3 | 10163412 | 30490236 | 641.39 | 189024 | 15.85 |  |  | 3.15 | ok |
| Bretagne2.j2k | 0 | Lean | 1 | 2592 | 1944 | 3 | 5038848 | 15116544 | 1637.62 | 98880 | 3.08 | 1535.97 | 96.73 |  | ok |
| Bretagne2.j2k | 0 | OpenJPEG | 1 | 2592 | 1944 | 3 | 5038848 | 15116544 | 699.50 | 69760 | 7.20 |  |  | 2.34 | ok |
| kodak_2layers_lrcp.j2c | 0 | Lean | 1 | 2048 | 1556 | 3 | 3186688 | 9560064 | 1003.96 | 137232 | 3.17 | 935.93 | 65.88 |  | ok |
| kodak_2layers_lrcp.j2c | 0 | OpenJPEG | 1 | 2048 | 1556 | 3 | 3186688 | 9560064 | 346.31 | 50832 | 9.20 |  |  | 2.90 | ok |
| 123.j2c | 0 | Lean | 1 | 1800 | 1800 | 1 | 3240000 | 3240000 | 627.62 | 56864 | 5.16 | 600.26 | 24.20 |  | ok |
| 123.j2c | 0 | OpenJPEG | 1 | 1800 | 1800 | 1 | 3240000 | 3240000 | 268.01 | 21136 | 12.09 |  |  | 2.34 | ok |
| movie_00000.j2k | 0 | Lean | 1 | 1920 | 1080 | 3 | 2073600 | 6220800 | 269.62 | 81440 | 7.69 | 224.73 | 42.04 |  | ok |
| movie_00000.j2k | 0 | OpenJPEG | 1 | 1920 | 1080 | 3 | 2073600 | 6220800 | 74.18 | 29328 | 27.95 |  |  | 3.63 | ok |
| _00042.j2k | 0 | Lean | 1 | 1920 | 1080 | 3 | 2073600 | 6220800 | 291.27 | 80928 | 7.12 | 245.95 | 43.32 |  | ok |
| _00042.j2k | 0 | OpenJPEG | 1 | 1920 | 1080 | 3 | 2073600 | 6220800 | 76.03 | 31376 | 27.27 |  |  | 3.83 | ok |
| test_lossless.j2k | 0 | Lean | 1 | 1024 | 1024 | 1 | 1048576 | 1048576 | 200.02 | 22560 | 5.24 | 190.07 | 7.75 |  | ok |
| test_lossless.j2k | 0 | OpenJPEG | 1 | 1024 | 1024 | 1 | 1048576 | 1048576 | 87.76 | 10384 | 11.95 |  |  | 2.28 | ok |
| pacs.ge.j2k | 0 | Lean | 1 | 512 | 512 | 1 | 262144 | 262144 | 50.66 | 13856 | 5.17 | 46.83 | 2.02 |  | ok |
| pacs.ge.j2k | 0 | OpenJPEG | 1 | 512 | 512 | 1 | 262144 | 262144 | 21.43 | 5776 | 12.23 |  |  | 2.36 | ok |
| buxI.j2k | 0 | Lean | 1 | 512 | 512 | 1 | 262144 | 262144 | 48.32 | 11808 | 5.43 | 44.67 | 1.97 |  | ok |
| buxI.j2k | 0 | OpenJPEG | 1 | 512 | 512 | 1 | 262144 | 262144 | 18.49 | 5776 | 14.18 |  |  | 2.61 | ok |
| issue208.jp2 | 0 | Lean | 1 | 842 | 1249 | 4 | 1051658 | 4206632 | 193.68 | 40464 | 5.43 | 163.37 | 26.35 |  | ok |
| issue208.jp2 | 0 | OpenJPEG | 1 | 842 | 1249 | 4 | 1051658 | 4206632 | 33.08 | 22624 | 31.79 |  |  | 5.85 | ok |
| issue559-eci-090-CIELab.jp2 | 0 | Lean | 1 | 424 | 212 | 3 | 89888 | 269664 | 44.36 | 10272 | 2.03 | 40.26 | 1.79 |  | ok |
| issue559-eci-090-CIELab.jp2 | 0 | OpenJPEG | 1 | 424 | 212 | 3 | 89888 | 269664 | 22.55 | 7584 | 3.99 |  |  | 1.97 | ok |
| cthead1.j2k | 0 | Lean | 1 | 256 | 256 | 1 | 65536 | 65536 | 9.42 | 6688 | 6.96 | 7.38 | 0.53 |  | ok |
| cthead1.j2k | 0 | OpenJPEG | 1 | 256 | 256 | 1 | 65536 | 65536 | 4.29 | 5312 | 15.29 |  |  | 2.20 | ok |
| issue19517-8.jpx | 1 | Lean | 1 | 6304 | 8403 | 4 | 52972512 | 211890048 | 5091.58 | 1931136 | 10.40 | 3756.26 | 1290.45 |  | ok |
| issue19517-8.jpx | 1 | OpenJPEG | 1 | 6304 | 8403 | 4 | 52972512 | 211890048 | 3141.09 | 920720 | 16.86 |  |  | 1.62 | ok |

Stage replica, serial Tier-1, 2 runs (`--stage-table --modes serial`), same build:

| file | r | mode | native samples | comps | wide retries (T1/dq/DWT/guard) | blocks compact/wide | T1 windows | parse+T2 ms | layout+alloc ms | Tier-1 ms | dequant ms | DWT 5/3 ms | DWT 9/7 ms | MCT ms | G.1+place ms | discarded compact ms | stage sum ms | replica wall ms | public ms | sum/public | top stage |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| p1_03.j2k | 0 | serial | 2621440 | 4 | 0 (0/0/0/0) | 2534/0 | 0 | 10.87 | 1.60 | 259.16 | 19.89 | 1.28 | 71.23 | 0.00 | 2.97 | 0.00 | 367.00 | 368.74 | 367.30 | 0.999 | Tier-1 71% |
| zoo1.jp2 | 0 | serial | 15245118 | 3 | 0 (0/0/0/0) | 4125/0 | 0 | 11.20 | 7.13 | 973.49 | 87.91 | 0.00 | 465.02 | 0.00 | 17.68 | 0.00 | 1562.42 | 1567.31 | 1568.83 | 0.996 | Tier-1 62% |
| kodak_2layers_lrcp.j2c | 0 | serial | 9560064 | 3 | 0 (0/0/0/0) | 9768/0 | 0 | 14.84 | 5.05 | 513.61 | 49.53 | 0.00 | 332.77 | 26.01 | 8.44 | 0.00 | 950.26 | 954.89 | 951.72 | 0.998 | Tier-1 54% |
| movie_00000.j2k | 0 | serial | 6220800 | 3 | 0 (0/0/0/0) | 291/0 | 0 | 0.96 | 2.85 | 38.09 | 3.27 | 28.56 | 0.00 | 107.63 | 5.13 | 0.00 | 186.50 | 187.03 | 186.93 | 0.998 | MCT 58% |
| _00042.j2k | 0 | serial | 6220800 | 3 | 0 (0/0/0/0) | 603/0 | 0 | 2.65 | 2.87 | 26.41 | 2.80 | 0.00 | 190.15 | 17.59 | 5.53 | 0.00 | 248.00 | 248.85 | 246.57 | 1.006 | DWT 9/7 77% |
| test_lossless.j2k | 0 | serial | 1048576 | 1 | 0 (0/0/0/0) | 259/0 | 0 | 0.53 | 0.41 | 176.32 | 8.02 | 5.55 | 0.00 | 0.00 | 1.02 | 0.00 | 191.85 | 192.20 | 191.27 | 1.003 | Tier-1 92% |
| issue208.jp2 | 0 | serial | 4206632 | 80 | 0 (0/0/0/0) | 1152/0 | 0 | 4.02 | 1.30 | 20.46 | 2.84 | 0.00 | 130.48 | 7.80 | 4.45 | 0.00 | 171.34 | 172.38 | 170.45 | 1.005 | DWT 9/7 76% |

### 2026-12-23 inverse 9/7, reversible colour transform, output packing (8.2i + 8.2j + 8.2l)

Same command and method as the previous section, load average 3 to 4 on 8 CPUs, so indicative.

| file | r | codec | threads | width | height | channels | pixels | raster bytes | process ms | peak KiB | Mpx/s | decode ms | pack ms | Lean/OpenJPEG | status |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| p0_07.j2k | 0 | Lean | 1 | 2048 | 2048 | 3 | 4194304 | 12582912 | 2069.09 | 81472 | 2.03 | 2054.71 | 7.66 |  | ok |
| p0_07.j2k | 0 | OpenJPEG | 1 | 2048 | 2048 | 3 | 4194304 | 12582912 | 856.18 | 57968 | 4.90 |  |  | 2.42 | ok |
| p0_08.j2k | 0 | Lean | 1 | 513 | 3072 | 3 | 1575936 | 4727808 | 987.68 | 58944 | 1.60 | 981.32 | 2.60 |  | ok |
| p0_08.j2k | 0 | OpenJPEG | 1 | 513 | 3072 | 3 | 1575936 | 4727808 | 403.83 | 29296 | 3.90 |  |  | 2.45 | ok |
| p1_03.j2k | 0 | Lean | 1 | 1024 | 1024 | 4 | 1048576 | 4194304 | 367.88 | 46144 | 2.85 | 361.97 | 2.44 |  | ok |
| p1_03.j2k | 0 | OpenJPEG | 1 | 1024 | 1024 | 4 | 1048576 | 4194304 | 134.67 | 35456 | 7.79 |  |  | 2.73 | ok |
| zoo1.jp2 | 0 | Lean | 1 | 3906 | 2602 | 3 | 10163412 | 30490236 | 1494.33 | 224304 | 6.80 | 1469.13 | 16.04 |  | ok |
| zoo1.jp2 | 0 | OpenJPEG | 1 | 3906 | 2602 | 3 | 10163412 | 30490236 | 641.25 | 188992 | 15.85 |  |  | 2.33 | ok |
| Bretagne2.j2k | 0 | Lean | 1 | 2592 | 1944 | 3 | 5038848 | 15116544 | 1388.21 | 108416 | 3.63 | 1372.33 | 9.85 |  | ok |
| Bretagne2.j2k | 0 | OpenJPEG | 1 | 2592 | 1944 | 3 | 5038848 | 15116544 | 692.45 | 69744 | 7.28 |  |  | 2.00 | ok |
| kodak_2layers_lrcp.j2c | 0 | Lean | 1 | 2048 | 1556 | 3 | 3186688 | 9560064 | 784.37 | 136768 | 4.06 | 774.01 | 5.79 |  | ok |
| kodak_2layers_lrcp.j2c | 0 | OpenJPEG | 1 | 2048 | 1556 | 3 | 3186688 | 9560064 | 337.02 | 50800 | 9.46 |  |  | 2.33 | ok |
| 123.j2c | 0 | Lean | 1 | 1800 | 1800 | 1 | 3240000 | 3240000 | 703.43 | 44096 | 4.61 | 697.78 | 1.84 |  | ok |
| 123.j2c | 0 | OpenJPEG | 1 | 1800 | 1800 | 1 | 3240000 | 3240000 | 289.00 | 21104 | 11.21 |  |  | 2.43 | ok |
| movie_00000.j2k | 0 | Lean | 1 | 1920 | 1080 | 3 | 2073600 | 6220800 | 102.20 | 80960 | 20.29 | 95.01 | 3.44 |  | ok |
| movie_00000.j2k | 0 | OpenJPEG | 1 | 1920 | 1080 | 3 | 2073600 | 6220800 | 73.50 | 29296 | 28.21 |  |  | 1.39 | ok |
| _00042.j2k | 0 | Lean | 1 | 1920 | 1080 | 3 | 2073600 | 6220800 | 112.56 | 81472 | 18.42 | 105.67 | 3.58 |  | ok |
| _00042.j2k | 0 | OpenJPEG | 1 | 1920 | 1080 | 3 | 2073600 | 6220800 | 78.59 | 31344 | 26.38 |  |  | 1.43 | ok |
| test_lossless.j2k | 0 | Lean | 1 | 1024 | 1024 | 1 | 1048576 | 1048576 | 212.01 | 19008 | 4.95 | 208.51 | 0.60 |  | ok |
| test_lossless.j2k | 0 | OpenJPEG | 1 | 1024 | 1024 | 1 | 1048576 | 1048576 | 94.35 | 10352 | 11.11 |  |  | 2.25 | ok |
| pacs.ge.j2k | 0 | Lean | 1 | 512 | 512 | 1 | 262144 | 262144 | 52.89 | 12864 | 4.96 | 50.50 | 0.17 |  | ok |
| pacs.ge.j2k | 0 | OpenJPEG | 1 | 512 | 512 | 1 | 262144 | 262144 | 22.97 | 5744 | 11.41 |  |  | 2.30 | ok |
| buxI.j2k | 0 | Lean | 1 | 512 | 512 | 1 | 262144 | 262144 | 44.19 | 10816 | 5.93 | 41.86 | 0.17 |  | ok |
| buxI.j2k | 0 | OpenJPEG | 1 | 512 | 512 | 1 | 262144 | 262144 | 18.84 | 5744 | 13.91 |  |  | 2.35 | ok |
| issue208.jp2 | 0 | Lean | 1 | 842 | 1249 | 4 | 1051658 | 4206632 | 74.96 | 38976 | 14.03 | 68.89 | 2.80 |  | ok |
| issue208.jp2 | 0 | OpenJPEG | 1 | 842 | 1249 | 4 | 1051658 | 4206632 | 34.91 | 22592 | 30.13 |  |  | 2.15 | ok |
| issue559-eci-090-CIELab.jp2 | 0 | Lean | 1 | 424 | 212 | 3 | 89888 | 269664 | 37.59 | 10304 | 2.39 | 35.51 | 0.18 |  | ok |
| issue559-eci-090-CIELab.jp2 | 0 | OpenJPEG | 1 | 424 | 212 | 3 | 89888 | 269664 | 24.93 | 7536 | 3.61 |  |  | 1.51 | ok |
| cthead1.j2k | 0 | Lean | 1 | 256 | 256 | 1 | 65536 | 65536 | 9.84 | 6720 | 6.66 | 8.04 | 0.05 |  | ok |
| cthead1.j2k | 0 | OpenJPEG | 1 | 256 | 256 | 1 | 65536 | 65536 | 4.88 | 5280 | 13.44 |  |  | 2.02 | ok |
| issue19517-8.jpx | 1 | Lean | 1 | 6304 | 8403 | 4 | 52972512 | 211890048 | 4209.81 | 1740864 | 12.58 | 4043.07 | 122.17 |  | ok |
| issue19517-8.jpx | 1 | OpenJPEG | 1 | 6304 | 8403 | 4 | 52972512 | 211890048 | 3273.37 | 920688 | 16.18 |  |  | 1.29 | ok |

### 2026-12-23 Tier-1 and MQ register kernels (8.2k, end of wave 46)

Same command and method. No agents were running, but the load average was 4 to 6 on 8 CPUs (it includes
the gate just before), so still indicative; 8.1b2 records the uncontended numbers.

| file | r | codec | threads | width | height | channels | pixels | raster bytes | process ms | peak KiB | Mpx/s | decode ms | pack ms | Lean/OpenJPEG | status |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| p0_07.j2k | 0 | Lean | 1 | 2048 | 2048 | 3 | 4194304 | 12582912 | 1393.28 | 81488 | 3.01 | 1379.99 | 8.19 |  | ok |
| p0_07.j2k | 0 | OpenJPEG | 1 | 2048 | 2048 | 3 | 4194304 | 12582912 | 858.06 | 57968 | 4.89 |  |  | 1.62 | ok |
| p0_08.j2k | 0 | Lean | 1 | 513 | 3072 | 3 | 1575936 | 4727808 | 619.47 | 59472 | 2.54 | 613.17 | 2.56 |  | ok |
| p0_08.j2k | 0 | OpenJPEG | 1 | 513 | 3072 | 3 | 1575936 | 4727808 | 397.64 | 29296 | 3.96 |  |  | 1.56 | ok |
| p1_03.j2k | 0 | Lean | 1 | 1024 | 1024 | 4 | 1048576 | 4194304 | 246.93 | 45136 | 4.25 | 241.64 | 2.42 |  | ok |
| p1_03.j2k | 0 | OpenJPEG | 1 | 1024 | 1024 | 4 | 1048576 | 4194304 | 133.58 | 35456 | 7.85 |  |  | 1.85 | ok |
| zoo1.jp2 | 0 | Lean | 1 | 3906 | 2602 | 3 | 10163412 | 30490236 | 1134.86 | 229456 | 8.96 | 1110.85 | 15.97 |  | ok |
| zoo1.jp2 | 0 | OpenJPEG | 1 | 3906 | 2602 | 3 | 10163412 | 30490236 | 638.51 | 188992 | 15.92 |  |  | 1.78 | ok |
| Bretagne2.j2k | 0 | Lean | 1 | 2592 | 1944 | 3 | 5038848 | 15116544 | 996.15 | 113232 | 5.06 | 981.47 | 9.24 |  | ok |
| Bretagne2.j2k | 0 | OpenJPEG | 1 | 2592 | 1944 | 3 | 5038848 | 15116544 | 683.16 | 69744 | 7.38 |  |  | 1.46 | ok |
| kodak_2layers_lrcp.j2c | 0 | Lean | 1 | 2048 | 1556 | 3 | 3186688 | 9560064 | 539.47 | 136784 | 5.91 | 529.77 | 5.17 |  | ok |
| kodak_2layers_lrcp.j2c | 0 | OpenJPEG | 1 | 2048 | 1556 | 3 | 3186688 | 9560064 | 326.28 | 50800 | 9.77 |  |  | 1.65 | ok |
| 123.j2c | 0 | Lean | 1 | 1800 | 1800 | 1 | 3240000 | 3240000 | 407.30 | 44624 | 7.95 | 402.66 | 1.72 |  | ok |
| 123.j2c | 0 | OpenJPEG | 1 | 1800 | 1800 | 1 | 3240000 | 3240000 | 271.24 | 21104 | 11.95 |  |  | 1.50 | ok |
| movie_00000.j2k | 0 | Lean | 1 | 1920 | 1080 | 3 | 2073600 | 6220800 | 76.46 | 80976 | 27.12 | 70.13 | 3.24 |  | ok |
| movie_00000.j2k | 0 | OpenJPEG | 1 | 1920 | 1080 | 3 | 2073600 | 6220800 | 71.14 | 29296 | 29.15 |  |  | 1.07 | ok |
| _00042.j2k | 0 | Lean | 1 | 1920 | 1080 | 3 | 2073600 | 6220800 | 91.19 | 80976 | 22.74 | 85.03 | 3.28 |  | ok |
| _00042.j2k | 0 | OpenJPEG | 1 | 1920 | 1080 | 3 | 2073600 | 6220800 | 72.20 | 31344 | 28.72 |  |  | 1.26 | ok |
| test_lossless.j2k | 0 | Lean | 1 | 1024 | 1024 | 1 | 1048576 | 1048576 | 131.57 | 19536 | 7.97 | 128.78 | 0.57 |  | ok |
| test_lossless.j2k | 0 | OpenJPEG | 1 | 1024 | 1024 | 1 | 1048576 | 1048576 | 89.66 | 10352 | 11.70 |  |  | 1.47 | ok |
| pacs.ge.j2k | 0 | Lean | 1 | 512 | 512 | 1 | 262144 | 262144 | 34.04 | 12880 | 7.70 | 32.21 | 0.16 |  | ok |
| pacs.ge.j2k | 0 | OpenJPEG | 1 | 512 | 512 | 1 | 262144 | 262144 | 22.08 | 5744 | 11.87 |  |  | 1.54 | ok |
| buxI.j2k | 0 | Lean | 1 | 512 | 512 | 1 | 262144 | 262144 | 28.08 | 10832 | 9.34 | 26.28 | 0.15 |  | ok |
| buxI.j2k | 0 | OpenJPEG | 1 | 512 | 512 | 1 | 262144 | 262144 | 17.82 | 5744 | 14.71 |  |  | 1.58 | ok |
| issue208.jp2 | 0 | Lean | 1 | 842 | 1249 | 4 | 1051658 | 4206632 | 57.94 | 40016 | 18.15 | 53.11 | 2.42 |  | ok |
| issue208.jp2 | 0 | OpenJPEG | 1 | 842 | 1249 | 4 | 1051658 | 4206632 | 31.95 | 22592 | 32.92 |  |  | 1.81 | ok |
| issue559-eci-090-CIELab.jp2 | 0 | Lean | 1 | 424 | 212 | 3 | 89888 | 269664 | 25.89 | 9808 | 3.47 | 24.05 | 0.16 |  | ok |
| issue559-eci-090-CIELab.jp2 | 0 | OpenJPEG | 1 | 424 | 212 | 3 | 89888 | 269664 | 23.27 | 7552 | 3.86 |  |  | 1.11 | ok |
| cthead1.j2k | 0 | Lean | 1 | 256 | 256 | 1 | 65536 | 65536 | 6.91 | 6736 | 9.49 | 5.32 | 0.04 |  | ok |
| cthead1.j2k | 0 | OpenJPEG | 1 | 256 | 256 | 1 | 65536 | 65536 | 4.31 | 5280 | 15.19 |  |  | 1.60 | ok |
| issue19517-8.jpx | 1 | Lean | 1 | 6304 | 8403 | 4 | 52972512 | 211890048 | 3311.53 | 1741392 | 16.00 | 3160.93 | 110.77 |  | ok |
| issue19517-8.jpx | 1 | OpenJPEG | 1 | 6304 | 8403 | 4 | 52972512 | 211890048 | 3005.89 | 920688 | 17.62 |  |  | 1.10 | ok |

### 2026-12-23 quiet-machine timings (task 8.1b2, at `83e1cbd`)

No other work was running (load 0.6 before the first run). Whole-process medians of 5 runs after one
warm-up. One CPU, both codecs pinned with `taskset -c 5`, because Lean's main thread can otherwise run
next to its single worker thread:
`taskset -c 5 python3 -I scripts/bench-decode.py compare --runs 5 --no-stages`

| file | r | codec | threads | width | height | channels | pixels | raster bytes | process ms | peak KiB | Mpx/s | decode ms | pack ms | Lean/OpenJPEG | status |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| p0_07.j2k | 0 | Lean | 1 | 2048 | 2048 | 3 | 4194304 | 12582912 | 1324.74 | 84512 | 3.17 | 1312.79 | 8.22 |  | ok |
| p0_07.j2k | 0 | OpenJPEG | 1 | 2048 | 2048 | 3 | 4194304 | 12582912 | 824.48 | 58016 | 5.09 |  |  | 1.61 | ok |
| p0_08.j2k | 0 | Lean | 1 | 513 | 3072 | 3 | 1575936 | 4727808 | 627.81 | 61984 | 2.51 | 621.48 | 2.56 |  | ok |
| p0_08.j2k | 0 | OpenJPEG | 1 | 513 | 3072 | 3 | 1575936 | 4727808 | 395.56 | 29344 | 3.98 |  |  | 1.59 | ok |
| p1_03.j2k | 0 | Lean | 1 | 1024 | 1024 | 4 | 1048576 | 4194304 | 251.21 | 48160 | 4.17 | 245.59 | 2.78 |  | ok |
| p1_03.j2k | 0 | OpenJPEG | 1 | 1024 | 1024 | 4 | 1048576 | 4194304 | 130.87 | 36032 | 8.01 |  |  | 1.92 | ok |
| zoo1.jp2 | 0 | Lean | 1 | 3906 | 2602 | 3 | 10163412 | 30490236 | 1155.98 | 231968 | 8.79 | 1132.11 | 15.89 |  | ok |
| zoo1.jp2 | 0 | OpenJPEG | 1 | 3906 | 2602 | 3 | 10163412 | 30490236 | 650.83 | 189728 | 15.62 |  |  | 1.78 | ok |
| Bretagne2.j2k | 0 | Lean | 1 | 2592 | 1944 | 3 | 5038848 | 15116544 | 1013.90 | 110112 | 4.97 | 999.65 | 8.82 |  | ok |
| Bretagne2.j2k | 0 | OpenJPEG | 1 | 2592 | 1944 | 3 | 5038848 | 15116544 | 722.38 | 69792 | 6.98 |  |  | 1.40 | ok |
| kodak_2layers_lrcp.j2c | 0 | Lean | 1 | 2048 | 1556 | 3 | 3186688 | 9560064 | 537.38 | 139808 | 5.93 | 526.27 | 5.19 |  | ok |
| kodak_2layers_lrcp.j2c | 0 | OpenJPEG | 1 | 2048 | 1556 | 3 | 3186688 | 9560064 | 347.80 | 51360 | 9.16 |  |  | 1.55 | ok |
| 123.j2c | 0 | Lean | 1 | 1800 | 1800 | 1 | 3240000 | 3240000 | 397.13 | 45600 | 8.16 | 392.54 | 1.72 |  | ok |
| 123.j2c | 0 | OpenJPEG | 1 | 1800 | 1800 | 1 | 3240000 | 3240000 | 265.20 | 21664 | 12.22 |  |  | 1.50 | ok |
| movie_00000.j2k | 0 | Lean | 1 | 1920 | 1080 | 3 | 2073600 | 6220800 | 73.69 | 68128 | 28.14 | 67.80 | 3.23 |  | ok |
| movie_00000.j2k | 0 | OpenJPEG | 1 | 1920 | 1080 | 3 | 2073600 | 6220800 | 74.52 | 30368 | 27.82 |  |  | 0.99 | ok |
| _00042.j2k | 0 | Lean | 1 | 1920 | 1080 | 3 | 2073600 | 6220800 | 88.58 | 82464 | 23.41 | 82.58 | 3.28 |  | ok |
| _00042.j2k | 0 | OpenJPEG | 1 | 1920 | 1080 | 3 | 2073600 | 6220800 | 84.06 | 31904 | 24.67 |  |  | 1.05 | ok |
| test_lossless.j2k | 0 | Lean | 1 | 1024 | 1024 | 1 | 1048576 | 1048576 | 129.70 | 20512 | 8.08 | 127.18 | 0.58 |  | ok |
| test_lossless.j2k | 0 | OpenJPEG | 1 | 1024 | 1024 | 1 | 1048576 | 1048576 | 89.62 | 10400 | 11.70 |  |  | 1.45 | ok |
| pacs.ge.j2k | 0 | Lean | 1 | 512 | 512 | 1 | 262144 | 262144 | 32.89 | 13856 | 7.97 | 31.21 | 0.15 |  | ok |
| pacs.ge.j2k | 0 | OpenJPEG | 1 | 512 | 512 | 1 | 262144 | 262144 | 22.06 | 6304 | 11.88 |  |  | 1.49 | ok |
| buxI.j2k | 0 | Lean | 1 | 512 | 512 | 1 | 262144 | 262144 | 27.48 | 12832 | 9.54 | 25.81 | 0.15 |  | ok |
| buxI.j2k | 0 | OpenJPEG | 1 | 512 | 512 | 1 | 262144 | 262144 | 17.67 | 6304 | 14.84 |  |  | 1.56 | ok |
| issue208.jp2 | 0 | Lean | 1 | 842 | 1249 | 4 | 1051658 | 4206632 | 65.56 | 42528 | 16.04 | 60.94 | 2.44 |  | ok |
| issue208.jp2 | 0 | OpenJPEG | 1 | 842 | 1249 | 4 | 1051658 | 4206632 | 37.92 | 23680 | 27.73 |  |  | 1.73 | ok |
| issue559-eci-090-CIELab.jp2 | 0 | Lean | 1 | 424 | 212 | 3 | 89888 | 269664 | 26.60 | 11296 | 3.38 | 24.91 | 0.16 |  | ok |
| issue559-eci-090-CIELab.jp2 | 0 | OpenJPEG | 1 | 424 | 212 | 3 | 89888 | 269664 | 22.95 | 7920 | 3.92 |  |  | 1.16 | ok |
| cthead1.j2k | 0 | Lean | 1 | 256 | 256 | 1 | 65536 | 65536 | 6.73 | 7712 | 9.73 | 5.30 | 0.04 |  | ok |
| cthead1.j2k | 0 | OpenJPEG | 1 | 256 | 256 | 1 | 65536 | 65536 | 4.26 | 5824 | 15.39 |  |  | 1.58 | ok |
| issue19517-8.jpx | 1 | Lean | 1 | 6304 | 8403 | 4 | 52972512 | 211890048 | 3128.67 | 1744928 | 16.93 | 2975.06 | 110.67 |  | ok |
| issue19517-8.jpx | 1 | OpenJPEG | 1 | 6304 | 8403 | 4 | 52972512 | 211890048 | 3104.02 | 920736 | 17.07 |  |  | 1.01 | ok |

Eight threads (`--lean-threads 8 --threads 8`, new flag; the ratio on each OpenJPEG row uses the
eight-threaded Lean time):

| file | r | codec | threads | width | height | channels | pixels | raster bytes | process ms | peak KiB | Mpx/s | decode ms | pack ms | Lean/OpenJPEG | status |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| p0_07.j2k | 0 | Lean | 8 | 2048 | 2048 | 3 | 4194304 | 12582912 | 328.07 | 88608 | 12.78 | 314.98 | 8.49 |  | ok |
| p0_07.j2k | 0 | OpenJPEG | 1 | 2048 | 2048 | 3 | 4194304 | 12582912 | 824.65 | 58016 | 5.09 |  |  | 0.40 | ok |
| p0_07.j2k | 0 | OpenJPEG | 8 | 2048 | 2048 | 3 | 4194304 | 12582912 | 424.20 | 58016 | 9.89 |  |  | 0.77 | ok |
| p0_08.j2k | 0 | Lean | 8 | 513 | 3072 | 3 | 1575936 | 4727808 | 152.62 | 63520 | 10.33 | 146.17 | 2.55 |  | ok |
| p0_08.j2k | 0 | OpenJPEG | 1 | 513 | 3072 | 3 | 1575936 | 4727808 | 398.22 | 29344 | 3.96 |  |  | 0.38 | ok |
| p0_08.j2k | 0 | OpenJPEG | 8 | 513 | 3072 | 3 | 1575936 | 4727808 | 87.04 | 31904 | 18.11 |  |  | 1.75 | ok |
| p1_03.j2k | 0 | Lean | 8 | 1024 | 1024 | 4 | 1048576 | 4194304 | 94.29 | 48160 | 11.12 | 88.89 | 2.49 |  | ok |
| p1_03.j2k | 0 | OpenJPEG | 1 | 1024 | 1024 | 4 | 1048576 | 4194304 | 143.60 | 35504 | 7.30 |  |  | 0.66 | ok |
| p1_03.j2k | 0 | OpenJPEG | 8 | 1024 | 1024 | 4 | 1048576 | 4194304 | 50.05 | 34928 | 20.95 |  |  | 1.88 | ok |
| zoo1.jp2 | 0 | Lean | 8 | 3906 | 2602 | 3 | 10163412 | 30490236 | 559.96 | 228896 | 18.15 | 535.64 | 15.87 |  | ok |
| zoo1.jp2 | 0 | OpenJPEG | 1 | 3906 | 2602 | 3 | 10163412 | 30490236 | 656.64 | 189040 | 15.48 |  |  | 0.85 | ok |
| zoo1.jp2 | 0 | OpenJPEG | 8 | 3906 | 2602 | 3 | 10163412 | 30490236 | 288.66 | 190352 | 35.21 |  |  | 1.94 | ok |
| Bretagne2.j2k | 0 | Lean | 8 | 2592 | 1944 | 3 | 5038848 | 15116544 | 227.70 | 125984 | 22.13 | 214.37 | 8.64 |  | ok |
| Bretagne2.j2k | 0 | OpenJPEG | 1 | 2592 | 1944 | 3 | 5038848 | 15116544 | 728.30 | 69792 | 6.92 |  |  | 0.31 | ok |
| Bretagne2.j2k | 0 | OpenJPEG | 8 | 2592 | 1944 | 3 | 5038848 | 15116544 | 229.07 | 69792 | 22.00 |  |  | 0.99 | ok |
| kodak_2layers_lrcp.j2c | 0 | Lean | 8 | 2048 | 1556 | 3 | 3186688 | 9560064 | 220.23 | 140320 | 14.47 | 210.33 | 5.19 |  | ok |
| kodak_2layers_lrcp.j2c | 0 | OpenJPEG | 1 | 2048 | 1556 | 3 | 3186688 | 9560064 | 345.57 | 50848 | 9.22 |  |  | 0.64 | ok |
| kodak_2layers_lrcp.j2c | 0 | OpenJPEG | 8 | 2048 | 1556 | 3 | 3186688 | 9560064 | 123.00 | 51872 | 25.91 |  |  | 1.79 | ok |
| 123.j2c | 0 | Lean | 8 | 1800 | 1800 | 1 | 3240000 | 3240000 | 137.15 | 43552 | 23.62 | 132.66 | 1.72 |  | ok |
| 123.j2c | 0 | OpenJPEG | 1 | 1800 | 1800 | 1 | 3240000 | 3240000 | 266.43 | 21152 | 12.16 |  |  | 0.51 | ok |
| 123.j2c | 0 | OpenJPEG | 8 | 1800 | 1800 | 1 | 3240000 | 3240000 | 58.41 | 21152 | 55.47 |  |  | 2.35 | ok |
| movie_00000.j2k | 0 | Lean | 8 | 1920 | 1080 | 3 | 2073600 | 6220800 | 39.81 | 65568 | 52.09 | 33.61 | 3.25 |  | ok |
| movie_00000.j2k | 0 | OpenJPEG | 1 | 1920 | 1080 | 3 | 2073600 | 6220800 | 74.81 | 29344 | 27.72 |  |  | 0.53 | ok |
| movie_00000.j2k | 0 | OpenJPEG | 8 | 1920 | 1080 | 3 | 2073600 | 6220800 | 54.00 | 30368 | 38.40 |  |  | 0.74 | ok |
| _00042.j2k | 0 | Lean | 8 | 1920 | 1080 | 3 | 2073600 | 6220800 | 56.34 | 81440 | 36.80 | 50.12 | 3.28 |  | ok |
| _00042.j2k | 0 | OpenJPEG | 1 | 1920 | 1080 | 3 | 2073600 | 6220800 | 76.73 | 31392 | 27.02 |  |  | 0.73 | ok |
| _00042.j2k | 0 | OpenJPEG | 8 | 1920 | 1080 | 3 | 2073600 | 6220800 | 61.20 | 31904 | 33.88 |  |  | 0.92 | ok |
| test_lossless.j2k | 0 | Lean | 8 | 1024 | 1024 | 1 | 1048576 | 1048576 | 51.31 | 20000 | 20.43 | 48.38 | 0.57 |  | ok |
| test_lossless.j2k | 0 | OpenJPEG | 1 | 1024 | 1024 | 1 | 1048576 | 1048576 | 87.68 | 10400 | 11.96 |  |  | 0.59 | ok |
| test_lossless.j2k | 0 | OpenJPEG | 8 | 1024 | 1024 | 1 | 1048576 | 1048576 | 21.85 | 10400 | 47.99 |  |  | 2.35 | ok |
| pacs.ge.j2k | 0 | Lean | 8 | 512 | 512 | 1 | 262144 | 262144 | 18.54 | 14880 | 14.14 | 16.65 | 0.16 |  | ok |
| pacs.ge.j2k | 0 | OpenJPEG | 1 | 512 | 512 | 1 | 262144 | 262144 | 21.53 | 5840 | 12.18 |  |  | 0.86 | ok |
| pacs.ge.j2k | 0 | OpenJPEG | 8 | 512 | 512 | 1 | 262144 | 262144 | 7.04 | 5792 | 37.22 |  |  | 2.63 | ok |
| buxI.j2k | 0 | Lean | 8 | 512 | 512 | 1 | 262144 | 262144 | 16.76 | 10784 | 15.64 | 14.83 | 0.15 |  | ok |
| buxI.j2k | 0 | OpenJPEG | 1 | 512 | 512 | 1 | 262144 | 262144 | 17.57 | 5808 | 14.92 |  |  | 0.95 | ok |
| buxI.j2k | 0 | OpenJPEG | 8 | 512 | 512 | 1 | 262144 | 262144 | 6.34 | 5792 | 41.36 |  |  | 2.64 | ok |
| issue208.jp2 | 0 | Lean | 8 | 842 | 1249 | 4 | 1051658 | 4206632 | 23.10 | 49696 | 45.52 | 18.31 | 2.42 |  | ok |
| issue208.jp2 | 0 | OpenJPEG | 1 | 842 | 1249 | 4 | 1051658 | 4206632 | 30.71 | 22640 | 34.25 |  |  | 0.75 | ok |
| issue208.jp2 | 0 | OpenJPEG | 8 | 842 | 1249 | 4 | 1051658 | 4206632 | 49.84 | 22688 | 21.10 |  |  | 0.46 | ok |
| issue559-eci-090-CIELab.jp2 | 0 | Lean | 8 | 424 | 212 | 3 | 89888 | 269664 | 7.87 | 14880 | 11.42 | 5.97 | 0.17 |  | ok |
| issue559-eci-090-CIELab.jp2 | 0 | OpenJPEG | 1 | 424 | 212 | 3 | 89888 | 269664 | 22.72 | 7584 | 3.96 |  |  | 0.35 | ok |
| issue559-eci-090-CIELab.jp2 | 0 | OpenJPEG | 8 | 424 | 212 | 3 | 89888 | 269664 | 19.24 | 7648 | 4.67 |  |  | 0.41 | ok |
| cthead1.j2k | 0 | Lean | 8 | 256 | 256 | 1 | 65536 | 65536 | 6.80 | 6688 | 9.64 | 5.28 | 0.04 |  | ok |
| cthead1.j2k | 0 | OpenJPEG | 1 | 256 | 256 | 1 | 65536 | 65536 | 4.23 | 5376 | 15.51 |  |  | 1.61 | ok |
| cthead1.j2k | 0 | OpenJPEG | 8 | 256 | 256 | 1 | 65536 | 65536 | 2.91 | 5888 | 22.49 |  |  | 2.33 | ok |
| issue19517-8.jpx | 1 | Lean | 8 | 6304 | 8403 | 4 | 52972512 | 211890048 | 1427.19 | 1748000 | 37.12 | 1273.40 | 110.76 |  | ok |
| issue19517-8.jpx | 1 | OpenJPEG | 1 | 6304 | 8403 | 4 | 52972512 | 211890048 | 3084.56 | 920736 | 17.17 |  |  | 0.46 | ok |
| issue19517-8.jpx | 1 | OpenJPEG | 8 | 6304 | 8403 | 4 | 52972512 | 211890048 | 1802.10 | 922784 | 29.39 |  |  | 0.79 | ok |

issue19517-8 at reduction 1 with 2 and 4 threads: Lean 2207.52 and 1501.52 ms (peak 1741856 and
1748000 KiB), OpenJPEG 2396.80 and 1835.70 ms (921248 and 921760 KiB).

## 2026-12-23 — sliding Tier-1 and tile windows (task 8.3d)

One window of at most 16 records per tile-component crosses bands and resolutions, small records share
a task, and the calling thread runs the first component. Whole processes, medians of 5, base commit
f1cd52a, `scripts/bench-decode.py compare --runs 5 --lean-threads 8 --threads 8` (load average 2 to 3
from another session, so the ratios carry some noise):

| file | Lean 8 threads ms | OpenJPEG 1 thread ms | ratio | OpenJPEG 8 threads ms | ratio |
|---|---|---|---|---|---|
| p0_07.j2k | 245.77 | 849.19 | 0.29 | 442.66 | 0.56 |
| p0_08.j2k | 151.09 | 407.64 | 0.37 | 93.72 | 1.61 |
| p1_03.j2k | 95.06 | 141.21 | 0.67 | 50.60 | 1.88 |
| zoo1.jp2 | 548.55 | 641.62 | 0.85 | 281.33 | 1.95 |
| Bretagne2.j2k | 232.08 | 695.79 | 0.33 | 244.76 | 0.95 |
| kodak_2layers_lrcp.j2c | 212.65 | 346.83 | 0.61 | 122.18 | 1.74 |
| 123.j2c | 100.57 | 274.22 | 0.37 | 66.50 | 1.51 |
| movie_00000.j2k | 37.30 | 73.86 | 0.50 | 51.00 | 0.73 |
| _00042.j2k | 57.62 | 73.26 | 0.79 | 58.06 | 0.99 |
| test_lossless.j2k | 35.61 | 92.53 | 0.38 | 24.78 | 1.44 |
| pacs.ge.j2k | 11.13 | 22.42 | 0.50 | 7.90 | 1.41 |
| buxI.j2k | 10.25 | 21.02 | 0.49 | 8.10 | 1.27 |
| issue208.jp2 | 27.74 | 33.59 | 0.83 | 53.04 | 0.52 |
| issue559-eci-090-CIELab.jp2 | 8.83 | 24.00 | 0.37 | 20.51 | 0.43 |
| cthead1.j2k | 3.93 | 4.45 | 0.88 | 3.16 | 1.24 |
| issue19517-8.jpx | 1357.85 | 3248.72 | 0.42 | 1781.17 | 0.76 |

All 16 files are below single-threaded OpenJPEG (cthead1 was 1.61); 7 of 16 are below OpenJPEG with 8
threads.

One CPU: a full run pinned to CPU 3 read 2.15 on p1_03 and 2.14 on zoo1, above the 2.0 target, but
OpenJPEG's own time on p1_03 was 27 % above the quiet-machine run, so that CPU was contended. The old
(7ca0191) and new binaries and OpenJPEG alternated on CPU 5 (8 rounds; cthead1 40, issue208 30), median CPU time:

| file | base ms | new ms | new/base | new/OpenJPEG |
|---|---|---|---|---|
| p1_03 | 255.9 | 249.8 | 0.976 | 1.89 |
| zoo1 | 1197.5 | 1212.8 | 1.013 | 1.89 |
| p0_07 | 1397.3 | 1424.1 | 1.019 | 1.63 |
| kodak_2layers_lrcp | 566.4 | 567.5 | 1.002 | 1.65 |
| issue208 | 68.7 | 69.4 | 1.010 | 1.78 |
| cthead1 | 7.0 | 7.1 | 1.019 | 1.63 |

The other 10 files were at most 1.65 in the contended run. Task 8.4 repeats the full one-CPU table on a
quiet machine.

## 2026-12-23 — M8 check (task 8.4)

At `03bddfa` (decoder sources of `d10d6b3`), aarch64, 8 CPUs, OpenJPEG 2.5.3, whole processes, medians
of 5 after a warm-up. `taskset -c 7 python3 -I scripts/bench-decode.py compare --runs 5 --no-stages`,
then the same without `taskset` and with `--lean-threads 8 --threads 8`. Other sessions kept the load
average between 4 and 10, so the times are slower than in 8.1b2 and only the ratios are of use.

| file | Lean 1 ms | OpenJPEG 1 ms | ratio | Lean 8 ms | OpenJPEG 1 ms | ratio | OpenJPEG 8 ms | ratio |
|---|---|---|---|---|---|---|---|---|
| p0_07.j2k | 2919.43 | 2200.57 | 1.33 | 439.49 | 1034.15 | 0.42 | 573.05 | 0.77 |
| p0_08.j2k | 1228.81 | 706.50 | 1.74 | 235.57 | 502.21 | 0.47 | 135.09 | 1.74 |
| p1_03.j2k | 470.99 | 253.33 | 1.86 | 137.24 | 194.61 | 0.71 | 68.50 | 2.00 |
| zoo1.jp2 | 2239.80 | 1284.58 | 1.74 | 780.83 | 794.77 | 0.98 | 367.62 | 2.12 |
| Bretagne2.j2k | 1686.46 | 1143.70 | 1.47 | 260.81 | 900.13 | 0.29 | 322.92 | 0.81 |
| kodak_2layers_lrcp.j2c | 953.72 | 576.72 | 1.65 | 289.56 | 459.33 | 0.63 | 168.30 | 1.72 |
| 123.j2c | 730.70 | 445.58 | 1.64 | 152.56 | 417.06 | 0.37 | 126.68 | 1.20 |
| movie_00000.j2k | 127.29 | 122.90 | 1.04 | 61.19 | 110.74 | 0.55 | 77.09 | 0.79 |
| _00042.j2k | 169.65 | 137.82 | 1.23 | 93.24 | 109.13 | 0.85 | 87.05 | 1.07 |
| test_lossless.j2k | 213.54 | 132.88 | 1.61 | 67.87 | 131.30 | 0.52 | 44.68 | 1.52 |
| pacs.ge.j2k | 51.85 | 32.40 | 1.60 | 18.98 | 32.99 | 0.58 | 12.99 | 1.46 |
| buxI.j2k | 42.08 | 26.68 | 1.58 | 17.43 | 26.39 | 0.66 | 11.41 | 1.53 |
| issue208.jp2 | 103.72 | 54.65 | 1.90 | 41.75 | 45.84 | 0.91 | 61.92 | 0.67 |
| issue559-eci-090-CIELab.jp2 | 39.87 | 35.96 | 1.11 | 16.40 | 35.89 | 0.46 | 27.77 | 0.59 |
| cthead1.j2k | 10.86 | 6.47 | 1.68 | 5.56 | 6.66 | 0.83 | 4.45 | 1.25 |
| issue19517-8.jpx | 5051.31 | 4554.01 | 1.11 | 2185.00 | 4967.90 | 0.44 | 2867.80 | 0.76 |

One thread: at most 1.90× on all 16 files (target 2×). Eight threads: faster than single-threaded
OpenJPEG on all 16 (at most 0.98×), faster than eight-threaded OpenJPEG on 6 of 16.

Because of the load the closest files were measured again with the two decoders alternating. One CPU,
median CPU time:

| file | pairs | Lean ms | OpenJPEG ms | ratio |
|---|---|---|---|---|
| zoo1.jp2 | 8 | 1743.9 | 906.7 | 1.92 |
| issue208.jp2 | 30 | 101.7 | 53.1 | 1.91 |
| p1_03.j2k | 10 | 371.7 | 196.2 | 1.89 |
| p0_08.j2k | 6 | 947.3 | 567.5 | 1.67 |
| p0_07.j2k | 4 | 1829.7 | 1180.1 | 1.55 |

Eight threads against one OpenJPEG thread, median wall time. A first alternating run at load 5 to 9
gave zoo1 1.01, issue208 1.05, _00042 0.84 and cthead1 0.87: eight threads do not get eight cores
there. The run below was then set up to count a group of pairs only if all other processes together
used less than one core while it ran (a rule fixed before the run):

| file | pairs | Lean 8 ms | OpenJPEG 1 ms | ratio | pairs slower | ratio in the rejected groups |
|---|---|---|---|---|---|---|
| zoo1.jp2 | 10 | 696.0 | 780.6 | 0.89 | 0 | 0.84 (2 pairs) |
| issue208.jp2 | 24 | 24.7 | 39.5 | 0.62 | 0 | — |
| _00042.j2k | 24 | 79.2 | 96.9 | 0.82 | 0 | 0.84 (8) |
| cthead1.j2k | 24 | 4.5 | 5.3 | 0.84 | 1 | 1.08 (16) |
| movie_00000.j2k | 24 | 46.7 | 92.4 | 0.50 | 0 | 0.51 (40) |
| p1_03.j2k | 12 | 106.0 | 168.9 | 0.63 | 0 | 0.65 (15) |

So both §6 targets hold, the second one when the cores are free. Margins are small on zoo1, issue208
and p1_03 (one thread) and on zoo1 (eight threads).
