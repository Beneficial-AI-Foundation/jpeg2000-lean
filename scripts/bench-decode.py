"""Plan §6 / §8.4 benchmark driver, shared by both compiled codec entry points."""

import argparse
import csv
from datetime import date
import hashlib
import json
import os
from pathlib import Path
import platform
from runpy import run_path
import shlex
import shutil
import statistics
import subprocess
import sys
import tempfile
import time


def raster(path):
    """Read shape and check 8-bit payload length after the measured process exits."""
    if path.suffix == ".tif":  # OpenJPEG preserves enumerated CMYK in uncompressed TIFF.
        read = run_path(str(Path(__file__).with_name("icc-apply.py")))["read_tiff"]
        w, h, nc, bits, payload = read(path)
        if bits != 8 or len(payload) != w * h * nc:
            raise ValueError("unexpected TIFF payload")
        return w, h, nc
    with path.open("rb") as f:
        magic = f.readline().strip()
        if magic in (b"P5", b"P6"):
            line = f.readline()
            while line.startswith(b"#"):
                line = f.readline()
            w, h = map(int, line.split())
            nc = 1 if magic == b"P5" else 3
            maximum = int(f.readline())
        elif magic == b"P7":
            fields = {}
            for line in f:
                if line.strip() == b"ENDHDR":
                    break
                if line.strip() and not line.startswith(b"#"):
                    k, v = line.split(maxsplit=1)
                    fields[k] = v
            w, h, nc, maximum = (int(fields[k]) for k in (b"WIDTH", b"HEIGHT", b"DEPTH", b"MAXVAL"))
        else:
            raise ValueError("expected P5, P6 or P7 output")
        if maximum != 255 or path.stat().st_size - f.tell() != w * h * nc:
            raise ValueError("unexpected PNM raster length or depth")
        return w, h, nc


def measured(command, env, verbose):
    """Time an isolated command. System time(1) obtains the decoder child's own peak."""
    if sys.platform == "darwin":
        wrapper = ["/usr/bin/time", "-l"]
    else:
        wrapper = ["/usr/bin/time", "-f", "%M bench_peak_KiB"]
    start = time.perf_counter_ns()
    p = subprocess.run(wrapper + command, capture_output=True, text=True, env=env)
    ns = time.perf_counter_ns() - start
    lines = p.stderr.splitlines()
    if p.returncode:
        detail = [s for s in lines if s.strip() and "bench_peak_KiB" not in s
                  and not s.startswith("Command exited")]
        raise ValueError(" / ".join(detail[-3:]) or f"exit {p.returncode}")
    if sys.platform == "darwin":
        rss = int(next(s.split()[0] for s in lines if "maximum resident set size" in s)) // 1024
    else:
        rss = int(next(s.split()[0] for s in lines if s.endswith(" bench_peak_KiB")))
    if verbose:
        print(f"{shlex.join(command)} -> {ns / 1e6:.3f} ms, {rss} KiB", file=sys.stderr)
    return ns, rss, p.stdout


def process_runs(codec, args, entry, path, reduce, threads, expected):
    rows = []
    lean = threads if codec == "Lean" else 1
    env = dict(os.environ, LC_ALL="C", LEAN_NUM_THREADS=str(lean))
    for i in range(args.runs + 1):
        with tempfile.TemporaryDirectory(prefix="bench-j2k-") as d:
            if codec == "Lean":
                out = Path(d, "out.pnm")
                cmd = [args.binary, "--one", str(path), str(reduce), str(out)]
            else:
                ext = entry.get("benchmark_openjpeg_format", "pnm")
                out = Path(d, "out." + ext)
                cmd = ["opj_decompress", "-i", str(path), "-o", str(out), "-threads",
                       str(threads), "-r", str(reduce), "-p", "8S"]
                if reduce == 0 and any(s != "1x1" for s in entry.get("codestream", {}).get("subsampling", [])):
                    cmd.append("-upsample")
            wall, rss, stdout = measured(cmd, env, args.verbose)
            shape = raster(out)
            if expected is not None and shape != expected:
                raise ValueError(f"output {shape} differs from expected {expected}")
            expected = shape
            detail = tuple(map(int, stdout.split())) if codec == "Lean" else ()
            if i:
                rows.append((wall, rss, detail))
    wall = statistics.median(r[0] for r in rows)
    peak = max(r[1] for r in rows)
    detail = [statistics.median(col) for col in zip(*(r[2] for r in rows))]
    return expected, wall, peak, detail


def parse_stage(stdout):
    """Parse the `key=value` line printed by `bench --stage-pass`."""
    return {k: int(v) for k, v in (f.split("=", 1) for f in stdout.split())}


# Clocked stages of `--stage-pass`, in pipeline order. Their sum is reconciled with the
# independent public `decodeCodestream` clock.
STAGES = ["parse", "alloc", "tier2", "layout", "t1c", "t1w", "dqc", "dqw", "d53c", "d53w",
          "d97c", "d97w", "mct", "place"]
CENTRED = ["layout", "t1c", "t1w", "dqc", "dqw", "d53c", "d53w", "d97c", "d97w", "mct"]


def stage_runs(args, path, reduce, native_samples, mode):
    rows = []
    for i in range(args.runs + 1):
        if mode == "--native-pass":
            _, _, stdout = measured([args.binary, mode, str(path), str(reduce)],
                                    dict(os.environ, LEAN_NUM_THREADS="1"), args.verbose)
            ns, samples = map(int, stdout.split())
            times = [ns]
        else:
            _, _, stdout = measured([args.binary, mode, str(path), str(reduce)],
                                    dict(os.environ, LEAN_NUM_THREADS="1"), args.verbose)
            d = parse_stage(stdout)
            samples = d["samples"]
            times = [d["parse"], d["alloc"], d["tier2"], sum(d[k] for k in CENTRED), d["place"],
                     d["wall"]]
        if samples != native_samples:
            raise ValueError(f"stage traversal returned {samples} native samples, expected {native_samples}")
        if i:
            rows.append(times)
    return [statistics.median(col) for col in zip(*rows)]


def pass_env(mode):
    """Serial passes pin the Lean task pool to one worker; default passes keep the runtime's."""
    env = dict(os.environ, LC_ALL="C")
    if mode == "serial":
        env["LEAN_NUM_THREADS"] = "1"
    else:
        env.pop("LEAN_NUM_THREADS", None)
    return env


def stage_table_runs(args, path, reduce, mode):
    """Alternate the public `decodeCodestream` process and the stage replica, one warm-up pair
    and `--runs` timed pairs, both in the given Tier-1 mode. Return medians and run lists."""
    env = pass_env(mode)
    public, stages = [], []
    for i in range(args.runs + 1):
        _, _, out = measured([args.binary, "--native-pass", str(path), str(reduce), mode], env,
                             args.verbose)
        ns, samples = map(int, out.split())
        _, _, out = measured([args.binary, "--stage-pass", str(path), str(reduce), mode], env,
                             args.verbose)
        d = parse_stage(out)
        if d["samples"] != samples:
            raise ValueError(f"stage replica returned {d['samples']} native samples, public {samples}")
        if i:
            public.append(ns)
            d["sum"] = sum(d[k] for k in STAGES)
            stages.append(d)
    med = {k: statistics.median(d[k] for d in stages) for k in stages[0]}
    return statistics.median(public), med, samples


def stage_table(args, entries, emit, cpus):
    """Task 8.1c: per-stage timings inside the checked centred-tile stage, reconciled with the
    public native decoder in the same Tier-1 mode."""
    header = ["file", "r", "mode", "native samples", "comps", "wide retries (T1/dq/DWT/guard)",
              "blocks compact/wide", "T1 windows", "parse+T2 ms", "layout+alloc ms", "Tier-1 ms",
              "dequant ms", "DWT 5/3 ms", "DWT 9/7 ms", "MCT ms", "G.1+place ms",
              "discarded compact ms", "stage sum ms", "replica wall ms", "public ms",
              "sum/public", "top stage"]
    emit(header)
    if not args.csv:
        emit(["---"] * len(header))
    failed = False

    def ms(ns):
        return f"{ns / 1e6:.2f}"

    def split(m, c, w):
        total = m[c] + m[w]
        return ms(total) + (f" (wide {ms(m[w])})" if m[w] else "")

    for entry in entries:
        path = args.root / entry["path"]
        reduce = args.reduce if args.reduce is not None else entry.get("benchmark_reduce", 0)
        for mode in args.modes.split(","):
            row = [path.name, reduce, mode]
            try:
                public, m, samples = stage_table_runs(args, path, reduce, mode)
                named = {"Tier-1": m["t1c"] + m["t1w"], "dequant": m["dqc"] + m["dqw"],
                         "DWT 5/3": m["d53c"] + m["d53w"], "DWT 9/7": m["d97c"] + m["d97w"],
                         "MCT": m["mct"], "G.1+place": m["place"],
                         "parse+T2": m["parse"] + m["tier2"], "layout+alloc": m["layout"] + m["alloc"]}
                top = max(named, key=named.get)
                row += [samples, int(m["comps"]),
                        f"{int(m['retries'])} ({int(m['rt1'])}/{int(m['rdq'])}/{int(m['rdwt'])}/{int(m['rguard'])})",
                        f"{int(m['blocksc'])}/{int(m['blocksw'])}", int(m["windows"]),
                        ms(m["parse"] + m["tier2"]), ms(m["layout"] + m["alloc"]),
                        split(m, "t1c", "t1w"), split(m, "dqc", "dqw"), split(m, "d53c", "d53w"),
                        split(m, "d97c", "d97w"),
                        ms(m["mct"]) + (f" ({int(m['mctwide'])}/{int(m['mcttiles'])} wide)" if m["mctwide"] else ""),
                        ms(m["place"]), ms(m["wasted"]), ms(m["sum"]), ms(m["wall"]), ms(public),
                        f"{m['sum'] / public:.3f}", f"{top} {100 * named[top] / m['sum']:.0f}%"]
            except (OSError, ValueError, KeyError) as exc:
                failed = True
                row.append("ERROR " + str(exc))
            emit(row + [""] * (len(header) - len(row)))
    return int(failed)


def positive(value):
    n = int(value)
    if n < 1:
        raise argparse.ArgumentTypeError("expected a positive integer")
    return n


def machine_info(cpus, codecs):
    git = ["git", "-C", str(Path(__file__).resolve().parents[1])]
    revision = subprocess.run(git + ["rev-parse", "--short", "HEAD"],
                              capture_output=True, text=True).stdout.strip() or "unknown"
    if subprocess.run(git + ["diff", "HEAD", "--quiet"], check=False).returncode:
        revision += " (modified)"
    parts = [date.today().isoformat(), revision, platform.machine(), platform.system(),
             platform.release(), f"{cpus} CPUs"]
    if any(codec == "OpenJPEG" for codec, _ in codecs):
        help_text = subprocess.run(["opj_decompress", "-h"], capture_output=True, text=True)
        for line in (help_text.stdout + help_text.stderr).splitlines():
            if "openjp2 library v" in line:
                parts.append("OpenJPEG " + line.split("openjp2 library v")[1].rstrip("."))
                break
    return ", ".join(parts)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=["compare", "openjpeg"])
    p.add_argument("--binary", default=".lake/build/bin/bench")
    p.add_argument("--runs", type=positive, default=5, help="measured processes after one warm-up")
    p.add_argument("--files", help="comma-separated manifest basenames (default: benchmark role)")
    p.add_argument("--manifest", type=Path, default=Path("corpus/manifest.json"))
    p.add_argument("--root", type=Path, default=Path("corpus/files"))
    p.add_argument("--reduce", type=int, help="override the benchmark's per-file reduction")
    p.add_argument("--threads", type=positive, help="additional OpenJPEG thread count")
    p.add_argument("--lean-threads", type=positive, default=1,
                   help="LEAN_NUM_THREADS of the Lean process (default 1)")
    p.add_argument("--lean-only", action="store_true", help="omit OpenJPEG from a comparison")
    p.add_argument("--no-stages", action="store_true", help="only time the public image process")
    p.add_argument("--csv", action="store_true")
    p.add_argument("--verbose", action="store_true", help="log each child command, wall time and RSS")
    p.add_argument("--stage-table", action="store_true",
                   help="only the per-stage replica against public decodeCodestream (task 8.1c)")
    p.add_argument("--modes", default="serial,default",
                   help="Tier-1 modes for --stage-table: serial (tier1BatchSize 1) and/or default")
    args = p.parse_args()
    if args.reduce is not None and args.reduce < 0:
        p.error("--reduce must be nonnegative")
    if args.mode == "openjpeg" and args.lean_only:
        p.error("--lean-only requires compare mode")
    cpus = len(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else os.cpu_count() or 1
    many = args.threads or (cpus if args.mode == "openjpeg" else 1)
    codecs = [("Lean", args.lean_threads)] if args.mode == "compare" else []
    if args.stage_table:
        if args.mode != "compare" or set(args.modes.split(",")) - {"serial", "default"}:
            p.error("--stage-table needs compare mode and --modes from serial,default")
    elif not args.lean_only:
        if shutil.which("opj_decompress"):
            codecs.extend(("OpenJPEG", n) for n in dict.fromkeys([1, many]))
        else:
            print("bench: opj_decompress not found, skipping OpenJPEG", file=sys.stderr)
    if not codecs:
        return 0

    manifest = json.loads(args.manifest.read_text())
    entries = manifest["files"] + manifest.get("pdf_jpx", [])
    if args.files is None:
        entries = [e for e in entries if "benchmark" in e["roles"]]
    else:
        names = set(args.files.split(","))
        entries = [e for e in entries if Path(e["path"]).name in names]
        missing = names - {Path(e["path"]).name for e in entries}
        if missing:
            p.error("unknown --files: " + ", ".join(sorted(missing)))

    def emit(fields):
        if args.csv:
            csv.writer(sys.stdout).writerow(fields)
        else:
            print("| " + " | ".join(str(f).replace("|", "\\|") for f in fields) + " |")
        sys.stdout.flush()

    def ms(ns):
        return f"{ns / 1e6:.2f}"

    if args.stage_table:
        print(f"# {machine_info(cpus, codecs)}, {args.runs} timed process pairs + 1 warm-up pair "
              f"per cell; affinity {sorted(os.sched_getaffinity(0)) if hasattr(os, 'sched_getaffinity') else 'n/a'}",
              flush=True)
        return stage_table(args, entries, emit, cpus)

    header = ["file", "r", "codec", "threads", "width", "height", "channels", "pixels",
              "raster bytes", "process ms", "peak KiB", "Mpx/s", "decode ms", "pack ms",
              "Lean/OpenJPEG", "status"]
    if not args.no_stages and args.mode == "compare":
        header += ["native samples", "decodeCodestream ms", "parse ms", "alloc ms", "packets ms",
                   "centred tile ms", "placement ms", "native stage pass ms", "stage/native"]
    print(f"# {machine_info(cpus, codecs)}, "
          f"{args.runs} timed fresh processes + 1 warm-up per cell", flush=True)
    emit(header)
    if not args.csv:
        emit(["---"] * len(header))
    failed = False
    for entry in entries:
        path = args.root / entry["path"]
        reduce = args.reduce if args.reduce is not None else entry.get("benchmark_reduce", 0)
        expected = None
        if reduce == entry.get("benchmark_reduce", 0) and "benchmark_output" in entry:
            expected = tuple(entry["benchmark_output"])
        elif reduce == 0 and "benchmark" in entry.get("roles", []):
            cs = entry.get("codestream", {})
            if all(k in cs for k in ("width", "height", "components")):
                expected = cs["width"], cs["height"], cs["components"]
        input_error = ""
        try:
            with path.open("rb") as source:
                if "sha256" in entry:
                    digest = hashlib.sha256()
                    for chunk in iter(lambda: source.read(1 << 20), b""):
                        digest.update(chunk)
                    if digest.hexdigest() != entry["sha256"]:
                        input_error = "input SHA-256 mismatch"
        except OSError as exc:
            input_error = str(exc)
        lean_wall = None
        for codec, n in codecs:
            row = [path.name, reduce, codec, n]
            try:
                if input_error:
                    raise ValueError(input_error)
                shape, wall, peak, detail = process_runs(codec, args, entry, path, reduce, n, expected)
                expected = shape
                w, h, nc = shape
                row += [w, h, nc, w * h, w * h * nc, ms(wall), peak, f"{w * h * 1000 / wall:.2f}"]
                row += [ms(detail[0]), ms(detail[1])] if detail else ["", ""]
                row += [f"{lean_wall / wall:.2f}" if lean_wall is not None else "", "ok"]
                if codec == "Lean":
                    lean_wall = wall
                    if not args.no_stages:
                        samples = int(detail[2])
                        native, = stage_runs(args, path, reduce, samples, "--native-pass")
                        stages = stage_runs(args, path, reduce, samples, "--stage-pass")
                        row += [samples, ms(native), *map(ms, stages), f"{stages[-1] / native:.2f}"]
            except (OSError, ValueError, KeyError) as exc:
                failed = True
                status = header.index("status")
                row = (row + [""] * status)[:status] + ["ERROR " + str(exc)]
            emit(row + [""] * (len(header) - len(row)))
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
