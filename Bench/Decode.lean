import JPEG2000.Image

/-!
# Public decoder benchmark (Plan.md §§6 and 8.4, T.800 Annexes B, D–G and I)

`--one INPUT REDUCE OUTPUT` decodes once, through the public image API, and writes
8-bit interleaved colours including opacity. `--stage-pass INPUT REDUCE` times a
separate traversal at the native decoder's packet, centred tile and G.1 boundaries.
The manifest CLI delegates to the shared process timer in scripts/bench-decode.py.
-/

namespace JPEG2000.Bench.Decode

open JPEG2000 JPEG2000.Header JPEG2000.TilePart

-- Keep the thunk evaluation inside the two clock reads in the compiled benchmark.
@[noinline] private def timed {α : Type} (f : Unit → Except Error α) : IO (α × Nat) := do
  let start ← IO.monoNanosNow
  let value ← IO.ofExcept (f ())
  let stop ← IO.monoNanosNow
  return (value, stop - start)

private def writeImage (path : System.FilePath) (data : ByteArray) (reduce : Nat) : IO Unit := do
  let (img, decodeNs) ← timed fun _ => decode {} data { reduce }
  let channels := (img.outChannels true).size
  let header := match channels with
    | 1 => s!"P5\n{img.width} {img.height}\n255\n"
    | 3 => s!"P6\n{img.width} {img.height}\n255\n"
    | _ => s!"P7\nWIDTH {img.width}\nHEIGHT {img.height}\nDEPTH {channels}\nMAXVAL 255\nENDHDR\n"
  let nativeSamples := img.decoded.comps.foldl (fun n c => n + c.width * c.height) 0
  let (out, packNs) ← timed fun _ => img.interleaved8 {} (withAlpha := true) (mode := .opj)
  IO.FS.withFile path .write fun h => do
    h.write header.toUTF8
    h.write out
  IO.println s!"{decodeNs} {packNs} {nativeSamples}"

-- Mirror only the ordering of Decode.withTiles. Delegate whole native tile dispatches,
-- including precision checks, compact/wide retries, inverse transforms and placement.
private def stagePass (data : ByteArray) (reduce : Nat) : IO Unit := do
  let L : Limits := {}
  let start ← IO.monoNanosNow
  let (h, parseNs) ← timed fun _ => do
    L.check Decode.loc .decompLevels reduce
    Header.parse L data
  let (initial, allocNs) ← timed fun _ => NativeOutput.allocOutput L h.siz reduce
  let mut planes := initial
  let (idx, indexNs) ← timed fun _ =>
    if h.ppm.segments.isEmpty then pure #[] else Tier2.Headers.ppmChunkIndex L h
  let mut packetNs := indexNs
  let mut centeredNs := 0
  let mut writeNs := 0
  let mut j := 0
  let mut passes := 0
  for t in [0:numTiles h.siz] do
    let mut store := none
    if let some tp := h.tiles[j]? then
      if tp.index == t then
        let (x, ns) ← timed fun _ => do
          let hs ← Tier2.Headers.headerStreamAt h data tp (idx.getD j #[])
          Tier2.Headers.decodeWithStream L h data tp hs passes
        store := some x
        passes := passes + x.passes
        j := j + 1
        packetNs := packetNs + ns
    let (tile, ns) ← timed fun _ => Decode.centeredTile L h data reduce t store
    centeredNs := centeredNs + ns
    let (next, ns) ← timed fun _ =>
      NativeOutput.writeTile L h.siz reduce tile.layout tile.coding planes tile.sources
    planes := next
    writeNs := writeNs + ns
  let stop ← IO.monoNanosNow
  let samples := planes.foldl (fun n p => n + p.rect.width * p.rect.height) 0
  IO.println s!"{parseNs} {allocNs} {packetNs} {centeredNs} {writeNs} {stop - start} {samples}"

private def reduction (arg : String) : IO Nat :=
  match arg.toNat? with
  | some n => pure n
  | none => throw (IO.userError "expected a nonnegative reduction")

end JPEG2000.Bench.Decode

open JPEG2000.Bench.Decode in
/-- Benchmark entry point. The manifest driver starts this executable afresh for each pass. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["--one", path, r, output] =>
    writeImage output (← IO.FS.readBinFile path) (← reduction r)
    return 0
  | ["--stage-pass", path, r] =>
    stagePass (← IO.FS.readBinFile path) (← reduction r)
    return 0
  | ["--native-pass", path, r] =>
    let data ← IO.FS.readBinFile path
    let reduce ← reduction r
    let (img, ns) ← timed fun _ => JPEG2000.decodeCodestream {} data reduce
    let samples := img.comps.foldl (fun n c => n + c.width * c.height) 0
    IO.println s!"{ns} {samples}"
    return 0
  | _ =>
    let binary ← IO.appPath
    let binDir := binary.parent.getD "."
    let driver := binDir / ".." / ".." / ".." / "scripts" / "bench-decode.py"
    let child ← IO.Process.spawn { cmd := "python3", args :=
      #["-I", driver.toString, "compare", "--binary", binary.toString] ++ args.toArray }
    child.wait
