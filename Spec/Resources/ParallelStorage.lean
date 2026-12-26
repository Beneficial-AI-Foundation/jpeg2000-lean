import Spec.Resources.ParallelWork
import Spec.Resources.Compiled.WideTier1

/-!
# Storage held at once by the parallel windows (Plan.md §§3, 4 S3, 6; T.800 B, D–G)

`ParallelWork` bounds everything the parallel decoder allocates over a run. This file bounds what
its three nested windows can hold at one moment, in logical bytes, from the parsed sizes:

* `recordLimit`: one code-block in flight, with its gathered input, working arrays and result;
* `records_held`: at most 112 blocks in the open Tier-1 windows, for all tiles and components;
* `tile_storage`: one tile of the window, with its finished and running components;
* `window_storage`: the whole tile window. `serialLimit` is the same sum with one tile, one
  component and one block at a time, so the two show what the parallel default costs.

When the compact attempt of a component fails, its window is dropped while its started tasks may
still run, and the wide attempt opens a new window. Both windows are counted.

Not in these figures: thread stacks, task objects and closures, allocator overhead, the input,
the parsed header and the output image (the same as in a serial run), and tasks that still run
after their component or the whole decoder has returned.
-/

namespace JPEG2000.Spec.Resources.ParallelStorage

open JPEG2000.Header JPEG2000.Tier2.Packet JPEG2000.Parallel
open JPEG2000.TileDispatch (Spatial innerLimits outerWidth)
open ReconstructionCost (Prices transformBudget)
open PacketTraversal (placementBudget)
open JPEG2000.Bytes (Plane)

/-! ## One code-block -/

/-- Finished 31-plane limbs that the compiled wide decoder can hold beside the current one
(`Compiled.WideTier1.limb_work`). The compact decoder has none. -/
def limbs (wide : Bool) (p : CompParams) (x : JPEG2000.WideAssembly.Record) : Nat :=
  if wide then (bandMb p x.1 x.2.1 + p.roiShift - (if x.2.2.included then x.2.2.zeroBitPlanes else 0) - 1)/31
  else 0

/-- Bytes of the bordered working arrays, eight per slot: flags, current magnitudes and finished
limbs. A block refused by the checks before allocation has none. -/
def arrays (wide : Bool) (data : ByteArray) (p : CompParams) (x : JPEG2000.WideAssembly.Record) : Nat :=
  let input := Assemble.tier1Input data x.2.2
  match (Tier1Work.preflight wide input.1 input.2 x.2.2.geom.rect.width x.2.2.geom.rect.height
      (JPEG2000.Tier1.Style.ofByte p.cbStyle) ((bandMb p x.1 x.2.1 + p.roiShift) -
        (if x.2.2.included then x.2.2.zeroBitPlanes else 0))).1 with
  | .error _ => 0
  | .ok _ => 8*((x.2.2.geom.rect.width+2)*(x.2.2.geom.rect.height+2)*(2+limbs wide p x))

/-- Bytes of the finished block that waits for its ordered placement, or of its error text. -/
def result (wide : Bool) (data : ByteArray) (p : CompParams) (x : JPEG2000.WideAssembly.Record) : Nat :=
  if wide then
    let r := JPEG2000.WideAssembly.decodeBlock data p x.1 x.2.1 x.2.2
    match r with
    | .ok cs => (cs.toList.map ReconstructionCost.blockCellBytes).sum
    | .error _ => ((DiagnosticCodeBlock.literalMessages r).map DiagnosticCost.Text.work).sum
  else
    let r := JPEG2000.ReversibleDispatch.checkedBlock data p x.1 x.2.1 x.2.2
    match r with
    | .ok o => o.plane.data.size + 8*o.flags.size
    | .error _ => ((DiagnosticCodeBlock.literalMessages r).map DiagnosticCost.Text.work).sum

/-- Storage of one block in flight, as if its input, working arrays and result were all alive:
gathered bytes, 32 bytes per segment descriptor, `arrays` and `result`. -/
def recordStorage (wide : Bool) (data : ByteArray) (p : CompParams)
    (x : JPEG2000.WideAssembly.Record) : Nat :=
  let input := Assemble.tier1Input data x.2.2
  input.1.size + 32*input.2.size + arrays wide data p x + result wide data p x

/-- Ceiling of `recordStorage` at the parsed limits. The constant is 11 bordered arrays of at
most 8196 slots and one result of at most `43*4096` bytes. -/
def recordLimit (L : Limits) (n : Nat) : Nat :=
  max 1 (SegmentHistory.rangeLimit L)*n + 32*SegmentHistory.segmentLimit L + 8*(8196*11) + 43*4096

/-- Every record of a parsed component, in either precision, fits `recordLimit`. -/
theorem record_storage {L : Limits} {h : Header} {data : ByteArray} {t : Nat}
    {g : Progression.Layout} {c : Coding} (parsed : Header.parse L data = .ok h)
    (layout : Progression.Layout.ofHeader h t = .ok (g,c)) (a : Option TileCodeBlocks)
    (stores : (ReconstructionCost.storeCaps L).Holds g a) (i : Fin g.numComps) (nl : Nat)
    (wide : Bool) :
    ∀ x ∈ JPEG2000.WideAssembly.records nl (AssemblyCost.selected a i),
      recordStorage wide data (g.comp i).params x ≤ recordLimit L data.size := by
  intro x hx
  unfold JPEG2000.WideAssembly.records at hx
  simp only [List.mem_flatMap,List.mem_map,List.mem_filter,Array.mem_toList_iff] at hx
  obtain ⟨r',_,pr,hp,bo,hb,cb',⟨hc,_⟩,rfl⟩ := hx
  obtain ⟨bytes,segs,flight⟩ := ReconstructionCost.block_workspace parsed layout i a _ stores
    r' pr hp bo hb cb' hc
  obtain ⟨compact,exact⟩ := ReconstructionCost.block_payload parsed layout i r' bo.band cb'
  obtain ⟨text₁,text₂⟩ := DiagnosticCodeBlock.worker_diagnostics data (g.comp i).params r' bo.band cb'
  have planes := (WideHeaderBounds.parsed_component_bounds parsed layout i 0).1.block_planes r' bo.band
  have finished : result wide data (g.comp i).params (r',bo.band,cb') ≤ 43*4096 := by
    cases wide with
    | true =>
      simp only [result,↓reduceIte]
      split
      · rename_i cs ok; exact (exact cs ok).2.2
      · omega
    | false =>
      simp only [result,Bool.false_eq_true,↓reduceIte]
      split
      · rename_i o ok; have := compact o ok; omega
      · omega
  have working : arrays wide data (g.comp i).params (r',bo.band,cb') ≤ 8*(8196*11) := by
    unfold arrays
    dsimp only
    split
    · exact Nat.zero_le _
    · rename_i kept ok
      have border := (flight wide kept ok).2.2
      refine Nat.mul_le_mul_left 8 (Nat.mul_le_mul (by omega) ?_)
      unfold limbs
      dsimp only
      split <;> omega
  change (Assemble.tier1Input data cb').1.size ≤ max 1 (SegmentHistory.rangeLimit L)*data.size at bytes
  change (Assemble.tier1Input data cb').2.size ≤ SegmentHistory.segmentLimit L at segs
  unfold recordStorage recordLimit
  dsimp only
  omega

/-! ## Windows of code-blocks -/

/-- Records that one Tier-1 fold holds at once: its window, or one record without a window. -/
def blockWidth (L : Limits) : Nat := max 1 (width L)

/-- Largest total charge held at once by `Parallel.foldSlide`, for either decision. -/
def foldPeak {α β σ ε : Type} (L : Limits) (weight : α → Nat) (charge : β → Nat) (f : α → β)
    (g : σ → β → Except ε σ) (xs : List α) (s : σ) : Nat :=
  if worthSliding L xs.length (xs.foldl (fun n x => n + weight x) 0) then
    slidePeak charge (width L) weight groupBytes (groupMost L) f g xs [] s
  else ((xs.map fun x => charge (f x)).max?).getD 0

private theorem foldPeak_le {α β σ ε : Type} (L : Limits) (weight : α → Nat) (charge : β → Nat)
    (cap : Nat) (f : α → β) (g : σ → β → Except ε σ) (xs : List α) (s : σ)
    (bound : ∀ x ∈ xs, charge (f x) ≤ cap) :
    foldPeak L weight charge f g xs s ≤ blockWidth L*cap := by
  unfold foldPeak blockWidth
  split
  · rename_i opens
    have pos : 0 < width L := by
      simp only [worthSliding,Bool.and_eq_true,decide_eq_true_eq] at opens
      omega
    refine Nat.le_trans (slidePeak_le charge cap _ pos weight _ _ f g xs [] s ⟨by simp,by simp [inFlight]⟩ ?_)
      (Nat.mul_le_mul_right _ (Nat.le_max_right ..))
    simpa [results] using bound
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_right cap (Nat.le_max_left 1 _))
    rw [Nat.one_mul]
    cases hm : (xs.map fun x => charge (f x)).max? with
    | none => exact Nat.zero_le _
    | some m =>
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.max?_mem hm)
      exact bound x hx

/-- **Tier-1 window at real block sizes.** The window of one attempt on a component, opened under
the limits `inner` that the nesting rule leaves it, holds at most `blockWidth inner` records of at
most `recordLimit` bytes, for any placement callback. -/
theorem tier1_storage {α β : Type} {L inner : Limits} {h : Header} {data : ByteArray} {t : Nat}
    {g : Progression.Layout} {c : Coding} (parsed : Header.parse L data = .ok h)
    (layout : Progression.Layout.ofHeader h t = .ok (g,c)) (a : Option TileCodeBlocks)
    (stores : (ReconstructionCost.storeCaps L).Holds g a) (i : Fin g.numComps) (nl : Nat)
    (wide : Bool) (decode : JPEG2000.WideAssembly.Record → β)
    (place : α → JPEG2000.WideAssembly.Record × β → Except Error α) (init : α) :
    foldPeak inner (fun x => codedBytes x.2.2)
        (fun y : JPEG2000.WideAssembly.Record × β => recordStorage wide data (g.comp i).params y.1)
        (fun x => (x,decode x)) place
        (JPEG2000.WideAssembly.records nl (AssemblyCost.selected a i)) init ≤
      blockWidth inner*recordLimit L data.size :=
  foldPeak_le _ _ _ _ _ _ _ _ (record_storage parsed layout a stores i nl wide)

/-- Tiles that the compiled window holds on this grid. -/
def tileWidth (L : Limits) (h : Header) : Nat := min (transformWidth L) (TilePart.numTiles h.siz)

/-- Nesting rule for every `Limits` and image: tiles, times components, times open block windows. -/
theorem nesting (L : Limits) (h : Header) (comps : Nat) :
    tileWidth L h*(min (transformWidth L) comps*blockWidth (innerLimits L h comps)) ≤ 112 := by
  rw [← Nat.mul_assoc]
  change outerWidth L h comps*_ ≤ _
  have outer : outerWidth L h comps ≤ 16 :=
    Nat.mul_le_mul (Nat.le_trans (Nat.min_le_left ..) (transformWidth_le L).2)
      (Nat.le_trans (Nat.min_le_left ..) (transformWidth_le L).2)
  unfold innerLimits
  split
  · have : blockWidth {L with tier1BatchSize := 1} = 1 := by
      simp only [blockWidth,width]; omega
    rw [this]; omega
  · rename_i few
    have : blockWidth L ≤ 16 := by unfold blockWidth width; omega
    exact Nat.le_trans (Nat.mul_le_mul (by omega : _ ≤ 7) this) (by decide)

/-- **All Tier-1 windows together.** For any tiles in flight, given by their component counts, the
open windows hold at most 112 blocks. A tile with many components does not change the rule for
another tile. -/
theorem records_held (L : Limits) (h : Header) (tiles : List Nat) (few : tiles.length ≤ tileWidth L h) :
    (tiles.map fun comps => min (transformWidth L) comps*blockWidth (innerLimits L h comps)).sum ≤ 112 := by
  cases hw : tileWidth L h with
  | zero =>
    have : tiles = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this]
  | succ w =>
    have each : ∀ ts : List Nat, (w+1)*(ts.map fun comps =>
        min (transformWidth L) comps*blockWidth (innerLimits L h comps)).sum ≤ ts.length*112 := by
      intro ts
      induction ts with
      | nil => simp
      | cons k ts ih =>
        have := nesting L h k
        rw [hw] at this
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.succ_mul] at this ih ⊢
        omega
    have total := Nat.le_trans (each tiles) (Nat.mul_le_mul_right 112 (hw ▸ few))
    exact Nat.le_of_mul_le_mul_left total (Nat.succ_pos w)

private theorem fill_count {α β δ σ ε : Type} (prod : σ → α → Except ε (β × σ)) (launch : β → δ)
    (n : Nat) (todo : List α) (a : σ) (q : List δ) :
    (fill prod launch n todo a q).1.length ≤ todo.length ∧
      (fill prod launch n todo a q).1.length + (fill prod launch n todo a q).2.2.1.length ≤
        todo.length + q.length := by
  fun_induction fill prod launch n todo a q <;> simp_all <;> omega

private theorem peak_grid {α β δ σ τ ε : Type} (w : Nat) (prod : σ → α → Except ε (β × σ))
    (launch : β → δ) (consume : τ → δ → Except ε τ) (todo : List α) (a : σ) (q : List δ)
    (e : Option ε) (b : τ) :
    tilesPeak (fun _ => 1) w prod launch consume todo a q e b ≤ todo.length + q.length := by
  have count : (topUp w prod launch todo a q e).1.length ≤ todo.length ∧
      (topUp w prod launch todo a q e).1.length + (topUp w prod launch todo a q e).2.2.1.length ≤
        todo.length + q.length := by
    unfold topUp
    split
    · exact fill_count ..
    · simp
  rw [tilesPeak]
  split
  · exact Nat.zero_le _
  · rename_i todo' a' d q' e' hr
    simp only [hr,List.length_cons] at count
    have lt : 2*todo'.length + q'.length < 2*todo.length + q.length := by omega
    have held : ((d :: q').map fun _ => 1).sum = q'.length+1 := by
      rw [List.map_const',List.sum_replicate_nat,List.length_cons,Nat.mul_one]
    dsimp only
    rw [held]
    split
    · omega
    · have := peak_grid w prod launch consume todo' a' q' e' (by assumption)
      omega
termination_by 2*todo.length + q.length

/-- The compiled tile window never holds more than `tileWidth` tiles, on any input. -/
theorem tiles_held {P T : Type} (L : Limits) (h : Header) (data : ByteArray)
    (idx : Array (Array Nat)) (initial : P) (tile : Nat → Option TileCodeBlocks → Except Error T)
    (saturated : T → Nat) (write : P → T → Except Error P) :
    tilesPeak (fun _ => 1) (transformWidth L) (JPEG2000.Decode.packetStep L h data idx)
      (fun (job : Nat × Option TileCodeBlocks) => Task.spawn fun _ => tile job.1 job.2)
      (fun s (job : Task (Except Error T)) => job.get >>= JPEG2000.Decode.placeOut saturated write s)
      (List.range (TilePart.numTiles h.siz)) (0,0) [] none (initial,0) ≤ tileWidth L h := by
  refine Nat.le_min.mpr ⟨?_,?_⟩
  · simpa using tilesPeak_le (fun _ => 1) 1 (transformWidth L) (JPEG2000.Decode.packetStep L h data idx)
      (fun (job : Nat × Option TileCodeBlocks) => Task.spawn fun _ => tile job.1 job.2)
      (fun s (job : Task (Except Error T)) => job.get >>= JPEG2000.Decode.placeOut saturated write s)
      (fun _ => Nat.le_refl _) (List.range (TilePart.numTiles h.siz)) (0,0) [] none (initial,0)
      (Nat.zero_le _) (by simp)
  · simpa using peak_grid (transformWidth L) (JPEG2000.Decode.packetStep L h data idx)
      (fun (job : Nat × Option TileCodeBlocks) => Task.spawn fun _ => tile job.1 job.2)
      (fun s (job : Task (Except Error T)) => job.get >>= JPEG2000.Decode.placeOut saturated write s)
      (List.range (TilePart.numTiles h.siz)) (0,0) [] none (initial,0)

/-! ## One tile -/

/-- Payload prices: only stored bytes count. -/
def payload : Prices := ⟨0,0,0,1,0⟩

/-- A component whose task runs, at any point of it: its Mallat planes, if they exist, and the
blocks in the windows of the compact and of the wide attempt. -/
structure Running (n : Nat) where
  /-- Component index. -/
  index : Fin n
  /-- Packed Mallat plane. -/
  packed : Option Plane
  /-- Wide Mallat plane. -/
  wide : Option JPEG2000.WideQuant.Plane
  /-- Blocks of the compact window. -/
  compactBlocks : List JPEG2000.WideAssembly.Record
  /-- Blocks of the wide window. -/
  wideBlocks : List JPEG2000.WideAssembly.Record

/-- What one tile of the window holds at a moment. The members say how each part arises in the
decoder: calls that returned, checked plane construction, and windows no wider than theirs. -/
structure Moment (L : Limits) (h : Header) (data : ByteArray) (red : Nat) where
  /-- Tile index. -/
  tile : Nat
  /-- Tile layout. -/
  layout : Progression.Layout
  /-- Tile coding. -/
  coding : Coding
  /-- Its packets. -/
  store : Option TileCodeBlocks
  /-- Finished components. -/
  done : List (Fin layout.numComps × Spatial)
  /-- Components of the open window. -/
  running : List (Running layout.numComps)
  /-- The layout is the tile's own. -/
  laid : Progression.Layout.ofHeader h tile = .ok (layout,coding)
  /-- The store comes from the tile's packets. -/
  read : ∃ idx j pb, SegmentHistory.packetStore L h data idx tile j pb = .ok store
  /-- The tile passed its sample check. -/
  admitted : Resources.tileCells layout red ≤ L.maxWorkSamples
  /-- Components finish in SIZ order. -/
  doneOrder : (done.map fun e => e.1.val).Sublist (List.range' 0 layout.numComps)
  /-- Each finished component is the decoder's. -/
  doneCalls : ∀ e ∈ done, JPEG2000.TileDispatch.component L h data layout coding store e.1 red = .ok e.2
  /-- Different components run. -/
  runningOrder : (running.map fun r => r.index.val).Sublist (List.range' 0 layout.numComps)
  /-- At most one component window runs. -/
  runningWidth : running.length ≤ transformWidth L
  /-- Packed planes come from the checked constructors. -/
  packedPlane : ∀ r ∈ running, ∀ p, r.packed = some p →
    NativeCost.PackedBuffer L (Assemble.reduceRect (layout.comp r.index).rect red) p
  /-- Wide planes come from the checked constructors. -/
  widePlane : ∀ r ∈ running, ∀ p, r.wide = some p →
    NativeCost.WideBuffer L data (Assemble.reduceRect (layout.comp r.index).rect red)
      (layout.comp r.index).params (h.siz.components.getD r.index default).depth.toNat red
      (Assemble.fracBitsOf h.siz (coding.mctApplies h.siz) r.index) p
  /-- Blocks belong to their component. -/
  blocks : ∀ r ∈ running, ∀ x ∈ r.compactBlocks ++ r.wideBlocks,
    x ∈ JPEG2000.WideAssembly.records ((layout.comp r.index).params.levels-red)
      (AssemblyCost.selected store r.index)
  /-- Each attempt has at most one window, under the limits of the nesting rule. -/
  windows : ∀ r ∈ running,
    r.compactBlocks.length ≤ blockWidth (innerLimits L h layout.numComps) ∧
      r.wideBlocks.length ≤ blockWidth (innerLimits L h layout.numComps)

variable {L : Limits} {h : Header} {data : ByteArray} {red : Nat}

/-- Bytes of a wide plane, each cell rounded up to whole bytes. -/
def wideBytes (p : JPEG2000.WideQuant.Plane) : Nat :=
  (p.samples.toArray.toList.map TileColorPlacement.signedBytes).sum

/-- Storage of a running component without its blocks: both Mallat planes and every cell that its
transforms write. -/
def Moment.component (m : Moment L h data red) (r : Running m.layout.numComps) : Nat :=
  (r.packed.map fun p : Plane => p.data.size).getD 0 + (r.wide.map wideBytes).getD 0 +
    ReconstructionCost.transforms payload L data (m.layout.comp r.index)
      (h.siz.components.getD r.index default).depth.toNat
      (Assemble.fracBitsOf h.siz (m.coding.mctApplies h.siz) r.index) red
      (AssemblyCost.selected m.store r.index)

/-- Storage of the blocks of a running component, in both windows. -/
def Moment.blockBytes (m : Moment L h data red) (r : Running m.layout.numComps) : Nat :=
  (r.compactBlocks.map (recordStorage false data (m.layout.comp r.index).params)).sum +
    (r.wideBlocks.map (recordStorage true data (m.layout.comp r.index).params)).sum

/-- Eight bytes per descriptor of the translated packet store. -/
def storeBytes : Option TileCodeBlocks → Nat
  | none => 0
  | some out => 8*SegmentHistory.storeSlots out

/-- Output of the colour step, once every component has finished. -/
def Moment.colour (m : Moment L h data red) : Nat :=
  match (TileColorPlacement.preColourMeter 0 L h data m.layout m.coding m.store red).1 with
  | .error _ => 0
  | .ok ps => (TileColorPlacement.sourcesMeter (ReconstructionCost.colourBytes L) L
      (m.coding.mctApplies h.siz) ps).2

/-- Storage of a tile beside the finished rasters, which `tile_storage` adds. -/
def Moment.bytes (m : Moment L h data red) : Nat :=
  storeBytes m.store + (m.running.map m.component).sum + (m.running.map m.blockBytes).sum + m.colour

/-- Blocks in flight in the tile, in the windows of both attempts. -/
def Moment.count (m : Moment L h data red) : Nat :=
  (m.running.map fun r => r.compactBlocks.length + r.wideBlocks.length).sum

/-- Ceiling of one tile in flight with `comps` components at once, blocks excluded: packet store,
finished rasters, two Mallat planes per running component, transforms and colour. -/
def tileLimit (L : Limits) (comps : Nat) : Nat :=
  8*SegmentHistory.translationBudget L +
    (4+TileColorPlacement.componentBytes L+4+47)*L.maxWorkSamples +
    comps*transformBudget payload L + placementBudget (ReconstructionCost.colourBytes L) L

private theorem packet_slots (parsed : Header.parse L data = .ok h) {idx : Array (Array Nat)}
    {t j pb : Nat} {a : Option TileCodeBlocks}
    (read : SegmentHistory.packetStore L h data idx t j pb = .ok a) :
    storeBytes a ≤ 8*SegmentHistory.translationBudget L := by
  unfold SegmentHistory.packetStore at read
  split at read
  · cases read; exact Nat.zero_le _
  · rename_i tp found
    obtain ⟨hs,_,read⟩ := Tier2Equiv.bind_ok read
    obtain ⟨out,decoded,read⟩ := Tier2Equiv.bind_ok read
    cases read
    unfold JPEG2000.Tier2.Headers.decodeWithStream at decoded
    obtain ⟨raw,made,decoded⟩ := Tier2Equiv.bind_ok decoded
    have same : raw = out := by
      cases hs with
      | none => cases decoded; rfl
      | some b =>
        dsimp only at decoded
        split at decoded
        · cases decoded
        · cases decoded; rfl
    exact Nat.mul_le_mul_left 8
      (SegmentHistory.raw_store_slots parsed (SegmentHistory.present_mem found) (same ▸ made))

private theorem sum_le {α : Type} (xs : List α) (f : α → Nat) (cap : Nat) (h : ∀ x ∈ xs, f x ≤ cap) :
    (xs.map f).sum ≤ xs.length*cap := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- **One tile in flight.** At any moment its packet store, its finished rasters with their
physical backings, its running components and its colour step fit `tileLimit` for the number of
running components, plus `recordLimit` for each block in flight. -/
theorem tile_storage (parsed : Header.parse L data = .ok h) (m : Moment L h data red) :
    ∃ bs : List TileColorPlacement.Backing,
      bs.map (·.source) = m.done.map (fun e => e.2.source) ∧
      (bs.map (·.logicalBytes)).sum + m.bytes ≤
        tileLimit L m.running.length + m.count*recordLimit L data.size := by
  obtain ⟨idx,j,pb,read⟩ := m.read
  obtain ⟨b,origin⟩ := NativeCost.packet_origin parsed read
  have stores : (ReconstructionCost.storeCaps L).Holds m.layout m.store :=
    fun i => SegmentHistory.selected_store_bounds parsed read i.val
  obtain ⟨bs,src,rasters⟩ := ReconstructionCost.prefix_backing parsed m.laid origin m.admitted m.done
    m.doneOrder m.doneCalls
  refine ⟨bs,src,?_⟩
  have slots := packet_slots parsed read
  have colour : m.colour ≤ placementBudget (ReconstructionCost.colourBytes L) L := by
    unfold Moment.colour
    split
    · exact Nat.zero_le _
    · exact ParallelWork.colour_le parsed read m.laid m.admitted ‹_› _
  have areas := Nat.le_trans (ReconstructionCost.areas_le m.layout red m.runningOrder) m.admitted
  rw [List.map_map] at areas
  have one : ∀ r ∈ m.running, m.component r ≤
      51*AssemblyCost.planeArea (m.layout.comp r.index) red + transformBudget payload L := by
    intro r hr
    have area := AssemblyCost.native_budget parsed m.laid m.store r.index red
    simp only [m.admitted,↓reduceIte] at area
    have depth := (WideHeaderBounds.parsed_component_bounds parsed m.laid r.index red).1.levels
    have wave := ReconstructionCost.transforms_bound payload L data (m.layout.comp r.index)
      (h.siz.components.getD r.index default).depth.toNat
      (Assemble.fracBitsOf h.siz (m.coding.mctApplies h.siz) r.index) red
      (AssemblyCost.selected m.store r.index) area.1 (by omega)
    have packed : (r.packed.map fun p : Plane => p.data.size).getD 0 ≤
        4*AssemblyCost.planeArea (m.layout.comp r.index) red := by
      cases hp : r.packed with
      | none => exact Nat.zero_le _
      | some p => exact Nat.le_of_eq (m.packedPlane r hr p hp).bytes
    have wide : (r.wide.map wideBytes).getD 0 ≤ 47*AssemblyCost.planeArea (m.layout.comp r.index) red := by
      cases hp : r.wide with
      | none => exact Nat.zero_le _
      | some p => exact ReconstructionCost.mallatBytes ((m.widePlane r hr p hp).mallat parsed m.laid)
    unfold Moment.component
    omega
  have planes : ∀ rs : List (Running m.layout.numComps), (∀ r ∈ rs, r ∈ m.running) →
      (rs.map m.component).sum ≤
        51*(rs.map ((fun j => AssemblyCost.planeArea (m.layout.comp j) red) ∘ fun r => r.index.val)).sum +
          rs.length*transformBudget payload L := by
    intro rs
    induction rs with
    | nil => intro _; simp
    | cons r rs ih =>
      intro mem
      have a := one r (mem r (by simp))
      have b := ih fun x hx => mem x (by simp [hx])
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.mul_add,Function.comp] at a b ⊢
      omega
  have running := planes m.running (fun _ h => h)
  have blocks : ∀ rs : List (Running m.layout.numComps), (∀ r ∈ rs, r ∈ m.running) →
      (rs.map m.blockBytes).sum ≤
        (rs.map fun r => r.compactBlocks.length + r.wideBlocks.length).sum*recordLimit L data.size := by
    intro rs
    induction rs with
    | nil => intro _; simp
    | cons r rs ih =>
      intro mem
      have b := ih fun x hx => mem x (by simp [hx])
      have hr := m.blocks r (mem r (by simp))
      have cap := fun wide => record_storage parsed m.laid m.store stores r.index
        ((m.layout.comp r.index).params.levels-red) wide
      have c := sum_le r.compactBlocks _ _ fun x hx => cap false x (hr x (List.mem_append_left _ hx))
      have w := sum_le r.wideBlocks _ _ fun x hx => cap true x (hr x (List.mem_append_right _ hx))
      simp only [List.map_cons,List.sum_cons,Nat.add_mul,Moment.blockBytes] at b ⊢
      omega
  have held := blocks m.running (fun _ h => h)
  unfold Moment.bytes tileLimit Moment.count
  simp only [Nat.add_mul] at rasters ⊢
  omega

/-- The windows of the decoder keep at most this many blocks in flight in a tile. -/
theorem count_le (m : Moment L h data red) :
    m.count ≤ 2*(min (transformWidth L) m.layout.numComps*blockWidth (innerLimits L h m.layout.numComps)) := by
  have len : m.running.length ≤ min (transformWidth L) m.layout.numComps := by
    have := m.runningOrder.length_le
    simp only [List.length_map,List.length_range'] at this
    exact Nat.le_min.mpr ⟨m.runningWidth,this⟩
  have each := sum_le m.running (fun r => r.compactBlocks.length + r.wideBlocks.length)
    (2*blockWidth (innerLimits L h m.layout.numComps))
    (fun r hr => by have := m.windows r hr; omega)
  refine Nat.le_trans each (Nat.le_trans (Nat.mul_le_mul_right _ len) (Nat.le_of_eq ?_))
  simp only [Nat.mul_left_comm]

/-! ## The whole tile window -/

/-- Ceiling of all windows: `tiles` tiles with `comps` components each, and `blocks` blocks. -/
def liveLimit (L : Limits) (n tiles comps blocks : Nat) : Nat :=
  tiles*tileLimit L comps + blocks*recordLimit L n

/-- One tile, one component and one block at a time: the same sum for the serial decoder. -/
def serialLimit (L : Limits) (n : Nat) : Nat := liveLimit L n 1 1 1

/-- All windows of the compiled decoder: four tiles, four components in each, and 112 blocks for
each of the two precision attempts. -/
def parallelLimit (L : Limits) (n : Nat) : Nat := liveLimit L n 4 4 224

/-- The difference in one line: three more tiles, twelve more component transforms and 223 more
blocks than the serial figure. -/
theorem parallel_eq (L : Limits) (n : Nat) :
    parallelLimit L n =
      serialLimit L n + 3*tileLimit L 1 + 12*transformBudget payload L + 223*recordLimit L n := by
  unfold parallelLimit serialLimit liveLimit tileLimit
  simp only [Nat.mul_add,Nat.one_mul]
  omega

/-- A serial decode, with one tile, one running component and one block, fits `serialLimit`. -/
theorem serial_storage (parsed : Header.parse L data = .ok h) (m : Moment L h data red)
    (alone : m.running.length ≤ 1) (single : m.count ≤ 1) :
    ∃ bs : List TileColorPlacement.Backing,
      bs.map (·.source) = m.done.map (fun e => e.2.source) ∧
      (bs.map (·.logicalBytes)).sum + m.bytes ≤ serialLimit L data.size := by
  obtain ⟨bs,src,cap⟩ := tile_storage parsed m
  refine ⟨bs,src,Nat.le_trans cap ?_⟩
  have a := Nat.mul_le_mul_right (transformBudget payload L) alone
  have b := Nat.mul_le_mul_right (recordLimit L data.size) single
  unfold serialLimit liveLimit tileLimit
  omega

/-- **S3 for the parallel decoder, storage held at once.** For any tiles in flight, no more than
the window holds (`tiles_held`), each at any moment of its reconstruction, there are physical
backings of the finished rasters such that everything together fits `parallelLimit`. It depends
only on the caller's limits and the input length. -/
theorem window_storage (parsed : Header.parse L data = .ok h) (ms : List (Moment L h data red))
    (few : ms.length ≤ tileWidth L h) :
    ∃ backing : Moment L h data red → List TileColorPlacement.Backing,
      (∀ m ∈ ms, (backing m).map (·.source) = m.done.map (fun e => e.2.source)) ∧
      (ms.map fun m => ((backing m).map (·.logicalBytes)).sum + m.bytes).sum ≤
        parallelLimit L data.size := by
  refine ⟨fun m => (tile_storage parsed m).choose,fun m _ => (tile_storage parsed m).choose_spec.1,?_⟩
  have wide := (transformWidth_le L).2
  have tiles : ms.length ≤ 4 := Nat.le_trans few (Nat.le_trans (Nat.min_le_left ..) wide)
  have held := records_held L h (ms.map fun m => m.layout.numComps) (by simpa using few)
  rw [List.map_map] at held
  have each : ∀ xs : List (Moment L h data red),
      (xs.map fun m => (((tile_storage parsed m).choose).map (·.logicalBytes)).sum + m.bytes).sum ≤
        xs.length*tileLimit L 4 + 2*(xs.map ((fun comps => min (transformWidth L) comps*
          blockWidth (innerLimits L h comps)) ∘ fun m => m.layout.numComps)).sum*recordLimit L data.size := by
    intro xs
    induction xs with
    | nil => simp
    | cons m xs ih =>
      have cap := (tile_storage parsed m).choose_spec.2
      have count := Nat.mul_le_mul_right (recordLimit L data.size) (count_le m)
      rw [Nat.mul_assoc 2] at count
      have comps := Nat.mul_le_mul_right (transformBudget payload L) (Nat.le_trans m.runningWidth wide)
      have limit : tileLimit L m.running.length ≤ tileLimit L 4 := by unfold tileLimit; omega
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.mul_add,Nat.add_mul,
        Function.comp] at ih ⊢
      omega
  refine Nat.le_trans (each ms) (Nat.add_le_add (Nat.mul_le_mul_right _ tiles) (Nat.mul_le_mul_right _ ?_))
  omega

end JPEG2000.Spec.Resources.ParallelStorage
