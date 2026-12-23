#!/usr/bin/env bash
# Re-check the project's compiled .olean files with a second kernel, lean4lean
# (task 9.4; Plan.md section 7, Phase 9; docs/verification.md). Run after `lake build`.
#
#   scripts/lean4lean-check.sh [OPTION ...] [MODULE ...]
#
# lean4lean (github.com/digama0/lean4lean) is a Lean 4 kernel written in Lean. For each module
# it loads the .olean files of the imports, then type-checks every declaration the module adds.
# It is not a Lake dependency of this project: two commits, pinned below by full hash, are
# fetched into a git-ignored directory and built there with this project's own toolchain.
#
# MODULE         check these modules and everything below them (default: JPEG2000 Spec Encode)
# --shard I/N    check only every N-th module, starting with the I-th (1 <= I <= N)
# --jobs J       1 (default) or 2 checker processes at a time
# --cpu-limit S  CPU seconds allowed per module (default 900; wall clock: four times that)
# --mem-limit M  address space allowed per checker process, in MiB (default 5000; 0: no limit)
# --budget S     start no new module once S CPU seconds are used; the rest count as skipped.
#                `--budget 0` only reports what the cache already holds.
# --no-cache     ignore earlier results (new ones are still stored)
# --require      fail (status 1) instead of skipping when lean4lean cannot be fetched
# --work DIR     where to fetch, build and cache (default .lake/lean4lean-check)
# --olean-dir D  check the .olean tree D instead of this project's (then MODULE is required)
#
# Exit status: 0 every selected module checked; 1 a declaration was rejected (or a pinned hash
# does not match, or the self-test failed); 2 usage or set-up error; 3 nothing rejected, but
# some modules were not checked (timed out, crashed, skipped); 77 the check did not run
# because lean4lean is not available here.
#
# Results are cached per module under a hash of its .olean files, those of every project
# module it imports (transitively), the checker binary and the fuel, so an interrupted run
# resumes where it stopped. Only passes are cached. CPU limits are used rather than wall
# clock because they are not affected by suspending the machine.
#
# Before checking anything the script runs a self-test: the checker must reject three small
# modules (a "proof" of False and a false equation, both stored without a kernel check, and
# an added axiom) and accept a sound one. Otherwise a pass would mean nothing.
set -euo pipefail

L4L_URL=https://github.com/digama0/lean4lean
L4L_REV=23fd0341e823a332ce5df21a1897c8afcbf34471
BAT_URL=https://github.com/leanprover-community/batteries
BAT_REV=b4b25a3886a16daacaf6615c2eea7170a6e8f458 # tag v4.36.0, from lean4lean's manifest
L4L_TOOLCHAIN=leanprover/lean4:v4.36.0
# lean4lean bounds its recursion by fuel. More fuel only lets it run longer; it accepts
# nothing it would otherwise reject. Running out is reported as TOOL, not as a rejection.
FUEL="${L4L_FUEL:---fuel:recDepth=1000000 --fuel:whnf=10000000 --fuel:whnfEager=100000000 --fuel:lazyDelta=1000000}"

export LC_ALL=C
repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
say() { echo "lean4lean-check: $*"; }
die() { local rc="$1"; shift; echo "lean4lean-check: $*" >&2; exit "$rc"; }
usage() { die 2 "$* (see $0 --help)"; }

shard=1/1 jobs=1 cpu_limit=900 mem_limit=5000 budget="" use_cache=1 require=0
work="$repo/.lake/lean4lean-check" olean_dir="" roots=()
while [ $# -gt 0 ]; do
  case "$1" in
    --shard|--jobs|--cpu-limit|--mem-limit|--budget|--work|--olean-dir)
      [ $# -ge 2 ] || usage "$1 needs a value" ;;
  esac
  case "$1" in
    --shard) shard="$2"; shift ;;
    --jobs) jobs="$2"; shift ;;
    --cpu-limit) cpu_limit="$2"; shift ;;
    --mem-limit) mem_limit="$2"; shift ;;
    --budget) budget="$2"; shift ;;
    --work) work="$2"; shift ;;
    --olean-dir) olean_dir="$2"; shift ;;
    --no-cache) use_cache=0 ;;
    --require) require=1 ;;
    -h|--help) awk 'NR>1 { if (!/^#/) exit; sub(/^# ?/, ""); print }' "$0"; exit 0 ;;
    -*) usage "unknown option $1" ;;
    *) roots+=("$1") ;;
  esac
  shift
done
for n in "$cpu_limit" "$mem_limit" "${budget:-0}"; do
  [[ "$n" =~ ^(0|[1-9][0-9]{0,8})$ ]] || usage "not a number: $n"
done
[ "$cpu_limit" -gt 0 ] || usage "--cpu-limit must be positive"
[[ "$jobs" =~ ^[12]$ ]] || usage "--jobs takes 1 or 2"
[[ "$shard" =~ ^([1-9][0-9]{0,3})/([1-9][0-9]{0,3})$ ]] || usage "--shard takes I/N"
shard_i="${BASH_REMATCH[1]}" shard_n="${BASH_REMATCH[2]}"
[ "$shard_i" -le "$shard_n" ] || usage "--shard I/N needs I <= N"
if [ -n "$olean_dir" ]; then
  [ ${#roots[@]} -gt 0 ] || usage "--olean-dir needs at least one MODULE"
  olean_dir="$(cd "$olean_dir" && pwd)" || die 2 "no such directory"
  src_dir="$olean_dir" src_ext=olean
else
  [ ${#roots[@]} -gt 0 ] || roots=(JPEG2000 Spec Encode)
  olean_dir="$repo/.lake/build/lib/lean" src_dir="$repo" src_ext=lean
fi
mkdir -p "$work"
work="$(cd "$work" && pwd)"
cd "$repo" # elan picks the toolchain from here

skip() { # the check cannot run on this machine
  if [ "$require" = 1 ]; then die 1 "NOT RUN (--require): $*"; fi
  die 77 "SKIPPED, nothing was checked: $*"
}

if command -v sha256sum >/dev/null; then sha() { sha256sum "$@"; }
elif command -v shasum >/dev/null; then sha() { shasum -a 256 "$@"; }
else skip "neither sha256sum nor shasum found"; fi
sha1of() { sha "$1" | cut -d' ' -f1; }

for t in git lake lean; do command -v "$t" >/dev/null || skip "$t not found"; done
ours="$(tr -d '[:space:]' <lean-toolchain)"
[ "$ours" = "$L4L_TOOLCHAIN" ] ||
  skip "this project uses $ours, the pinned lean4lean commit needs $L4L_TOOLCHAIN; pin a lean4lean commit whose lean-toolchain matches (and batteries from its lake-manifest.json)"

# --- Fetch ------------------------------------------------------------------------------
g() { # git, without the user's configuration, hooks, credentials or prompts
  GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_TERMINAL_PROMPT=0 \
    git -c core.hooksPath=/dev/null -c credential.helper= -c fetch.fsckObjects=true "$@"
}
fetch() { # fetch NAME URL REV: leaves a clean checkout of exactly REV in $work/NAME
  local dir="$work/$1" got
  if [ "$(g -C "$dir" rev-parse --verify -q HEAD 2>/dev/null || true)" != "$3" ] ||
     [ ! -d "$dir/.git" ]; then
    say "fetching $2 @ $3"
    rm -rf "$dir"
    g init -q "$dir"
    if ! g -C "$dir" fetch -q --depth 1 "$2" "$3" 2>"$work/fetch.log"; then
      cat "$work/fetch.log" >&2
      rm -rf "$dir"
      skip "cannot fetch $2 (message above)"
    fi
    g -C "$dir" -c advice.detachedHead=false checkout -q --detach FETCH_HEAD
  fi
  got="$(g -C "$dir" rev-parse HEAD)"
  [ "$got" = "$3" ] || die 1 "HASH MISMATCH for $2: expected $3, got $got"
  # Only Lake's build directory may differ from the commit.
  got="$(g -C "$dir" status --porcelain --ignored --untracked-files=normal | grep -v '^!! \.lake/$' || true)"
  [ -z "$got" ] || die 1 "$dir differs from commit $3 (delete it to fetch it again):
$got"
}
fetch lean4lean "$L4L_URL" "$L4L_REV"
fetch batteries "$BAT_URL" "$BAT_REV"
[ "$(tr -d '[:space:]' <"$work/lean4lean/lean-toolchain")" = "$L4L_TOOLCHAIN" ] ||
  die 2 "lean4lean @ $L4L_REV does not use $L4L_TOOLCHAIN"

# --- Build ------------------------------------------------------------------------------
# Our own small package next to the checkouts. Upstream's executable matches module names by
# prefix and replays all matches at once on task threads; this driver handles exactly one
# module on the main thread and separates "rejected" from "gave up".
drv="$work/driver"
mkdir -p "$drv/new"
printf '%s\n' "$L4L_TOOLCHAIN" >"$drv/new/lean-toolchain"
cat >"$drv/new/lakefile.toml" <<'EOF'
name = "l4lcheck"

# Path dependencies: the root package's `batteries` replaces the git one lean4lean asks for,
# so Lake downloads nothing.
[[require]]
name = "batteries"
path = "../batteries"

[[require]]
name = "lean4lean"
path = "../lean4lean"

[[lean_exe]]
name = "l4lcheck"
root = "L4LCheck"
supportInterpreter = true
EOF
cat >"$drv/new/L4LCheck.lean" <<'EOF'
import Lean4Lean.Replay

open Lean

/-- Overlay `--fuel:field=value` flags on the default `FuelConfig`, through its JSON form. -/
def fuelOf (flags : List String) : IO Lean4Lean.FuelConfig := do
  let .obj m := toJson ({} : Lean4Lean.FuelConfig) | throw <| IO.userError "FuelConfig: not an object"
  let mut obj := m
  for flag in flags do
    let some rest := flag.dropPrefix? "--fuel:" | throw <| IO.userError s!"unknown flag {flag}"
    let [field, value] := rest.toString.splitOn "=" | throw <| IO.userError s!"malformed flag {flag}"
    unless obj.contains field do throw <| IO.userError s!"unknown fuel field {field}"
    obj := obj.insert field (← IO.ofExcept (Json.parse value))
  IO.ofExcept (fromJson? (.obj obj))

/-- The complete data of a module. A module split into `.olean`, `.olean.server` and
`.olean.private` must be read together: the later parts point into the earlier ones. -/
def moduleData (m : Name) : IO ModuleData := do
  let base ← findOLean m
  let mut files := #[base]
  for level in [OLeanLevel.server, .private] do
    let f := level.adjustFileName base
    if ← f.pathExists then files := files.push f
  let some (data, _) := (← readModuleDataParts files).back? | throw <| IO.userError s!"{m}: no data"
  return data

/-- Depth-first walk of the imports: prints `module import…` with imports before importers.
Only modules with an `.olean` below `dir` are followed and printed. -/
partial def list (dir : System.FilePath) (m : Name) (seen : NameSet) : IO NameSet := do
  if seen.contains m then return seen
  let mut seen := seen.insert m
  let mut line := toString m
  for i in (← moduleData m).imports do
    if ← (modToFilePath dir i.module "olean").pathExists then
      seen ← list dir i.module seen
      line := line ++ " " ++ toString i.module
  IO.println line
  return seen

/-- Peak resident memory of this process in KiB (Linux; `-` elsewhere). -/
def peakRSS : IO String := do
  try
    for l in ← IO.FS.lines "/proc/self/status" do
      if l.startsWith "VmHWM:" then
        return String.ofList (l.toList.filter Char.isDigit)
    return "-"
  catch _ => return "-"

/-- Resource limits of lean4lean itself, as opposed to a rejected declaration. -/
def gaveUp (msg : String) : Bool :=
  ["deterministic timeout", "deep recursion", "excessive memory"].any
    fun s => (msg.splitOn s).length > 1

/-- Is this `Replay`'s report about a declaration (as opposed to, say, an unreadable file)?
These are the only messages it raises once the imports are loaded. -/
def aboutDeclaration (msg : String) : Bool :=
  ["at ", "Invalid constructor", "Invalid recursor", "No such constructor", "No such recursor"].any
    fun s => msg.startsWith s

/-- `list DIR MODULE…`, or `check [--fuel:…] MODULE`.
Exit status of `check`: 0 accepted, 10 rejected, 11 ran out of fuel, 1 anything else. -/
unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  match args with
  | "list" :: dir :: mods =>
    let mut seen : NameSet := {}
    for m in mods do seen ← list dir m.toName seen
    return 0
  | "check" :: rest =>
    let (flags, [m]) := rest.partition (·.startsWith "-")
      | throw <| IO.userError "check takes one module"
    let fuel ← fuelOf flags
    let data ← moduleData m.toName
    let mut skipped := 0
    for ci in data.constants do
      if ci matches .axiomInfo _ then
        IO.println s!"REJECTED: {m} declares the axiom {ci.name}"
        return 10
      -- `replay` leaves these out: they are never part of a proof.
      if ci.isUnsafe || ci.isPartial then skipped := skipped + 1
      else
        for c in ci.getUsedConstants do
          if c == ``sorryAx then
            IO.println s!"REJECTED: {ci.name} uses {c}"
            return 10
    try
      let n ← Lean4Lean.Replay.replayFromImports m.toName (fuel := fuel)
      IO.println s!"RESULT {n} {data.constants.size} {skipped} {← peakRSS}"
      return 0
    catch e =>
      let msg := toString e
      if gaveUp msg then
        IO.println s!"GAVE UP: {msg}"
        return 11
      unless aboutDeclaration msg do throw e
      IO.println s!"REJECTED: {msg}"
      return 10
  | _ => throw <| IO.userError "usage: list DIR MODULE… | check [--fuel:…] MODULE"
EOF
# The self-test modules. `debug.skipKernelTC` stores a declaration without the kernel check.
st="$drv/new/selftest"
mkdir -p "$st"
cat >"$st/L4LGood.lean" <<'EOF'
inductive Tree | leaf | node (l r : Tree)
def Tree.size : Tree → Nat | leaf => 1 | node l r => l.size + r.size
theorem Tree.size_pos : (t : Tree) → 0 < t.size
  | leaf => Nat.one_pos
  | node l _ => Nat.add_pos_left l.size_pos _
theorem big : 2 ^ 64 % 1000 = 616 := by decide
EOF
unchecked() { # unchecked TYPE VALUE: a theorem added with the kernel check switched off
  printf '%s\n' 'import Lean.Elab.Command' 'open Lean' 'set_option debug.skipKernelTC true in' \
    'run_cmd Elab.Command.liftCoreM <| addDecl (.thmDecl' \
    "  { name := \`bad, levelParams := [], type := $1, value := $2 })"
}
unchecked 'mkConst ``False' 'mkConst ``True.intro' >"$st/L4LFalse.lean"
unchecked 'toExpr (2 + 2 : Nat) |> fun a => mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) a (toExpr (5 : Nat))' \
  'mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (toExpr (4 : Nat))' >"$st/L4LEq.lean"
echo 'axiom bad : False' >"$st/L4LAxiom.lean"

LEAN_SYSROOT="$(lean --print-prefix)"
export LEAN_SYSROOT
checker="$drv/.lake/build/bin/l4lcheck"
want="$(cat "$drv/new"/lean-toolchain "$drv/new"/*.toml "$drv/new"/*.lean "$st"/*.lean | sha | cut -d' ' -f1) $L4L_REV $BAT_REV"
# The stamp names the sources and the binary built from them; any difference rebuilds.
if [ ! -x "$checker" ] || [ "$(cat "$drv/stamp" 2>/dev/null || true)" != "$want $(sha1of "$checker")" ]; then
  say "building the checker (first run or changed script)"
  rm -rf "$drv/stamp" "$drv/selftest" "$drv/lake-manifest.json"
  cp -R "$drv/new/." "$drv/"
  # Two threads: this machine may be shared.
  LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}" nice lake -d "$drv" build l4lcheck >"$work/build.log" 2>&1 ||
    { tail -n 30 "$work/build.log" >&2; die 2 "building lean4lean failed (log: $work/build.log)"; }
  for m in L4LGood L4LFalse L4LEq L4LAxiom; do
    lean --root="$drv/selftest" -o "$drv/selftest/$m.olean" "$drv/selftest/$m.lean" >"$work/selftest.log" 2>&1 ||
      { cat "$work/selftest.log" >&2; die 2 "compiling self-test module $m failed"; }
  done
  printf '%s %s\n' "$want" "$(sha1of "$checker")" >"$drv/stamp"
fi
rm -rf "$drv/new"
checker_id="$(sha1of "$checker")"

# --- Running one module -------------------------------------------------------------------
run="$(mktemp -d "${TMPDIR:-/tmp}/l4l.XXXXXX")"
trap 'rm -rf "$run"' EXIT
wall=()
for t in timeout gtimeout; do
  if command -v "$t" >/dev/null; then wall=("$t" --foreground $((cpu_limit * 4))); break; fi
done
if [ "$mem_limit" != 0 ] && ! (ulimit -v $((mem_limit * 1024))) 2>/dev/null; then
  say "warning: this system cannot limit a process's memory (ulimit -v)"
  mem_limit=0
fi
TIMEFORMAT='%U %S'
check() { # check OLEAN_DIR MODULE LOG: sets rc and cpu
  rc=0
  # The inner braces matter: `time ( exec ... )` as a last command prints nothing in bash.
  { time { (
      ulimit -c 0
      # The checker recurses on the main thread; its fuel, not the stack, is the bound.
      ulimit -s unlimited 2>/dev/null || ulimit -s "$(ulimit -H -s)" 2>/dev/null || true
      if [ "$mem_limit" != 0 ]; then ulimit -v $((mem_limit * 1024)); fi
      ulimit -S -t "$cpu_limit"
      # shellcheck disable=SC2086 # FUEL is a list of flags
      LEAN_BACKTRACE=0 LEAN_PATH="$1" exec nice ${wall[@]+"${wall[@]}"} "$checker" check $FUEL "$2" >"$3" 2>&1
    ) 2>/dev/null; }; } 2>"$3.time" || rc=$?
  cpu="$(awk 'END { printf "%.1f", $1 + $2 }' "$3.time")"
}

selftest() { # selftest MODULE STATUS TEXT: the module must give this status and message
  check "$drv/selftest" "$1" "$run/self"
  if [ "$rc" != "$2" ] || ! grep -q "$3" "$run/self"; then
    cat "$run/self" >&2
    die 1 "SELF-TEST FAILED: $1 gave status $rc, expected $2 and '$3'"
  fi
}
selftest L4LGood 0 '^RESULT '
selftest L4LFalse 10 '^REJECTED: at bad: .*type mismatch'
selftest L4LEq 10 '^REJECTED: at bad: .*type mismatch'
selftest L4LAxiom 10 'declares the axiom bad'
say "self-test passed: a sound module accepted; a false proof, a false equation and an axiom rejected"

# --- Which modules --------------------------------------------------------------------------
if [ "$src_ext" = lean ]; then
  # Stale .olean files would be checked in place of the current sources.
  lake --no-build build >"$run/fresh" 2>&1 ||
    { tail -n 5 "$run/fresh" >&2; die 2 "the build is missing or out of date: run lake build first"; }
fi
for r in "${roots[@]}"; do
  [[ "$r" =~ ^[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*$ ]] || usage "bad module name $r"
  p="${r//./\/}"
  { [ ! -f "$src_dir/$p.$src_ext" ] || echo "$p"
    [ ! -d "$src_dir/$p" ] || (cd "$src_dir" && find "$p" -name "*.$src_ext" | sed "s/\.$src_ext\$//"); }
done | sort -u | tr / . >"$run/all"
[ -s "$run/all" ] || die 2 "no modules found under: ${roots[*]}"
awk -v i="$shard_i" -v n="$shard_n" 'NR % n == i % n' "$run/all" >"$run/selected"
total="$(wc -l <"$run/selected" | tr -d ' ')"

# A result depends on the module, on everything it imports from the project, and on the
# checker. `list` prints imports first, so their keys exist when an importer needs them.
built=()
while read -r m; do
  if [ -f "$olean_dir/${m//./\/}.olean" ]; then built+=("$m"); fi
done <"$run/selected"
mkdir -p "$run/key" "$work/cache"
if [ ${#built[@]} -gt 0 ]; then
  LEAN_PATH="$olean_dir" "$checker" list "$olean_dir" "${built[@]}" >"$run/graph" ||
    die 2 "cannot read the imports of the .olean files"
  while read -r m imports; do
    f="$olean_dir/${m//./\/}.olean"
    { echo "$checker_id $FUEL"
      for x in "$f" "$f.server" "$f.private"; do if [ -f "$x" ]; then sha <"$x"; fi; done
      for i in $imports; do cat "$run/key/$i"; done
    } | sha | cut -d' ' -f1 >"$run/key/$m"
  done <"$run/graph"
  outside="$(cut -d' ' -f1 "$run/graph" | sort | comm -23 - "$run/all" | wc -l | tr -d ' ')"
  [ "$outside" = 0 ] ||
    say "note: $outside imported project module(s) lie outside ${roots[*]} and are taken as given"
fi

# --- Check ----------------------------------------------------------------------------------
say "$total module(s) selected of $(wc -l <"$run/all" | tr -d ' '), shard $shard; per module: $cpu_limit CPU s, $mem_limit MiB"
# Result lines: STATUS MODULE CPU DECLARATIONS CONSTANTS UNSAFE_OR_PARTIAL PEAK_KIB CACHED
worker() { # worker K: modules K, K+jobs, ...
  local m key used=0 line status log="$run/log.$1"
  awk -v k="$1" -v j="$jobs" 'NR % j == k % j' "$run/selected" >"$run/list.$1"
  while read -r m <&3; do
    if [ ! -f "$run/key/$m" ]; then echo "skipped $m 0 (no .olean: not built)"; continue; fi
    key="$(cat "$run/key/$m")"
    if [ "$use_cache" = 1 ] && [ -s "$work/cache/$key" ]; then
      echo "ok $m $(cat "$work/cache/$key") cached"
      continue
    fi
    if [ -n "$budget" ] && awk -v u="$used" -v b="$budget" -v j="$jobs" 'BEGIN { exit !(u >= b / j) }'; then
      echo "skipped $m 0 (CPU budget used up)"
      continue
    fi
    check "$olean_dir" "$m" "$log"
    used="$(awk -v a="$used" -v b="$cpu" 'BEGIN { print a + b }')"
    line="$(sed -n 's/^RESULT //p' "$log")"
    case "$rc" in
      # Lean code continues with a default value after a panic, so such a run is no pass.
      0) status=ok; if [ -z "$line" ] || grep -q '^PANIC' "$log"; then status=crashed; fi ;;
      10) status=FAILED ;;
      11) status=gave-up ;;
      124 | 137 | 152) status=timed-out ;;
      *) status=crashed
         if grep -Eiq 'out of memory|bad_alloc|failed to create thread|cannot allocate|failed to read file' "$log"; then
           status=out-of-memory; fi ;;
    esac
    if [ "$status" = ok ]; then
      echo "$cpu $line" >"$work/cache/$key.$$.$1"
      mv "$work/cache/$key.$$.$1" "$work/cache/$key"
      echo "ok $m $cpu $line new"
    else
      echo "$status $m $cpu (exit $rc)"
      { echo "--- $status: $m"
        # Printing a rejected term panics harmlessly inside Lean's pretty printer.
        grep -Ev '^PANIC at .*EnvExtension.getStateImpl|Error pretty printing expression' "$log" | tail -c 6000 || true
      } >&2
    fi
  done 3<"$run/list.$1"
}
interrupted=0
trap 'interrupted=1' INT TERM
pids=()
for ((k = 1; k <= jobs; k++)); do
  worker "$k" | tee "$run/result.$k" &
  pids+=($!)
done
for p in "${pids[@]}"; do wait "$p" || true; done

# --- Summary --------------------------------------------------------------------------------
cat "$run"/result.* >"$run/results"
names() { awk -v s="$1" 'BEGIN { split(s, a, "|"); for (i in a) want[a[i]] } $1 in want { print "    " $2 " (" $1 ", " $3 " CPU s)" }' "$run/results"; }
count() { awk -v s="$1" 'BEGIN { split(s, a, "|"); for (i in a) want[a[i]] } $1 in want { n++ } END { print n + 0 }' "$run/results"; }
ok="$(count ok)" failed="$(count FAILED)" slow="$(count timed-out)"
tool="$(count 'gave-up|crashed|out-of-memory')"
skipped=$((total - ok - failed - slow - tool)) # includes modules an interrupted run never reached
say "summary, shard $shard of ${roots[*]}:"
awk '$1 == "ok" { n++; c += $3; d += $4; k += $5; u += $6; if ($7 + 0 > r) { r = $7; w = $2 } if ($3 + 0 > t) { t = $3; v = $2 } if ($NF == "cached") h++ }
  END { printf "  checked    %d (%d of them from the cache)\n", n, h
        if (n) printf "             %d declarations accepted; %d constants, %d of them unsafe or partial and not checked\n             %.0f CPU s, most %.0f s (%s); peak memory %.0f MiB (%s)\n", d, k, u, c, t, v, r / 1024, w }' "$run/results"
echo "  FAILED     $failed"; names FAILED
echo "  timed out  $slow"; names timed-out
echo "  tool error $tool"; names 'gave-up|crashed|out-of-memory'
echo "  skipped    $skipped"
[ "$interrupted" = 0 ] || say "interrupted; run again to resume"
if [ "$failed" -gt 0 ]; then
  say "REJECTED: lean4lean does not accept $failed module(s)"; exit 1
elif [ "$ok" != "$total" ]; then
  say "INCOMPLETE: $((total - ok)) of $total module(s) were not checked"; exit 3
fi
say "OK: all $total module(s) checked"
