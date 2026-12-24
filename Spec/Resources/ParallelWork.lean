import Spec.Parallel
import Spec.Resources.PublicAPI

/-!
# Work of the parallel decoder over the serial S3 figures (Plan.md §§3, 4 S3, 6; T.800 B, D–G)

The compiled decoder runs three nested windows: tiles (`Parallel.pipelineSlide`), the components
of a tile (`Parallel.windowMapCaller`) and the code-blocks of a tile-component
(`Parallel.foldSlide`). Results and first errors are the serial ones (`Spec.Parallel`). What a
window can add is work on items that the serial loop never reaches because an earlier item
fails. This file prices that work with the meters behind `PublicAPI.codestream_resources`.

* Code-blocks: `tier1_work`, `tier1_reserved`. The public component charge already reserves
  both full Tier-1 walks, so the block window adds nothing to it.
* Components: `tile_work`. At most three more components, within the ceiling of the tile.
* Tiles: `ahead_trace`. At most three more tiles, each priced from its actual cursors.
* Decoder: `codestream_work`, `decode_work`. `take_extra` and `take_all` carry the same step
  for any other price per item, such as the compiled meters.

Every charge is a count of the S3 model. Task objects, thread stacks and time are not part of it.
-/

namespace JPEG2000.Spec.Resources.ParallelWork

open JPEG2000.Header JPEG2000.Tier2.Packet JPEG2000.Parallel
open JPEG2000.TileDispatch (Spatial)
open PacketTraversal

/-! ## Prices of a longer prefix -/

/-- Any price per item: running `k ≤ m + e` items instead of `m` costs at most `e` items more. -/
theorem take_extra {α : Type} (price : α → Nat) (cap : Nat) (xs : List α)
    (bound : ∀ x ∈ xs, price x ≤ cap) {m k e : Nat} (h : k ≤ m+e) :
    ((xs.take k).map price).sum ≤ ((xs.take m).map price).sum + e*cap := by
  induction xs generalizing m k e with
  | nil => simp
  | cons x xs ih =>
    have here := bound x (by simp)
    have tail := fun {m k e} => @ih (fun y hy => bound y (by simp [hy])) m k e
    cases k with
    | zero => simp
    | succ k =>
      cases m with
      | succ m =>
        have := @tail m k e (by omega)
        simp only [List.take_succ_cons,List.map_cons,List.sum_cons]
        omega
      | zero =>
        obtain ⟨e,rfl⟩ : ∃ d, e = d+1 := ⟨e-1,by omega⟩
        have := @tail 0 k e (by omega)
        simp only [List.take_succ_cons,List.map_cons,List.sum_cons,List.take_zero,List.map_nil,
          List.sum_nil,Nat.succ_mul] at *
        omega

/-- Any price per item: a prefix costs at most the whole list. -/
theorem take_all {α : Type} (price : α → Nat) (xs : List α) (k : Nat) :
    ((xs.take k).map price).sum ≤ (xs.map price).sum := by
  conv => rhs; rw [← List.take_append_drop k xs,List.map_append,List.sum_append]
  exact Nat.le_add_right ..

/-- A longer prefix costs at least as much. -/
theorem take_mono {α : Type} (price : α → Nat) (xs : List α) {m k : Nat} (h : m ≤ k) :
    ((xs.take m).map price).sum ≤ ((xs.take k).map price).sum := by
  have := take_all price (xs.take k) m
  rwa [List.take_take,Nat.min_eq_left h] at this

/-! ## Code-blocks of one tile-component -/

/-- Records that `Parallel.foldSlide` decodes: those of the sliding window when it opens, else
the serial ones up to the first error. They are a prefix of the traversal order. -/
def foldReads {α β σ ε : Type} (L : Limits) (weight : α → Nat) (f : α → β) (g : σ → β → Except ε σ)
    (xs : List α) (s : σ) : Nat :=
  if worthSliding L xs.length (xs.foldl (fun n x => n + weight x) 0) then
    slideReads (width L) weight groupBytes (groupMost L) f g xs [] s
  else commits g (xs.map f) s

/-- At most fifteen records past the first error, for every limit record. -/
theorem foldReads_le {α β σ ε : Type} (L : Limits) (weight : α → Nat) (f : α → β)
    (g : σ → β → Except ε σ) (xs : List α) (s : σ) :
    foldReads L weight f g xs s ≤ commits g (xs.map f) s + 15 := by
  unfold foldReads
  split
  · rename_i opens
    have pos : 0 < width L := by
      simp only [worthSliding,Bool.and_eq_true,decide_eq_true_eq] at opens
      omega
    exact (foldSlide_bounds L weight f g xs s (fun _ => 0) 0 (fun _ _ => Nat.le_refl _) pos).1
  · omega

/-- Work of one Tier-1 reader call on a record: range checks, gather and the decoding passes. -/
def readerCost (wide : Bool) (data : ByteArray) (p : CompParams)
    (x : JPEG2000.WideAssembly.Record) : Nat :=
  AssemblyCost.readerWork wide data p x.1 x.2.1 x.2.2

private theorem sum_flat {α β : Type} (xs : List α) (f : α → List β) (w : β → Nat) :
    ((xs.flatMap f).map w).sum = (xs.map fun x => ((f x).map w).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]

private theorem sum_filter {α : Type} (xs : List α) (p : α → Bool) (w : α → Nat) :
    ((xs.filter p).map w).sum = (xs.map fun x => if p x then w x else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h,ih]

/-- The window's record list carries exactly the charges of one full assembly walk. -/
theorem records_sum (nl : Nat) (ps : Array (Array PrecinctOut))
    (w : Nat → JPEG2000.Tier2.Geometry.Band → CodeBlock → Nat) :
    ((JPEG2000.WideAssembly.records nl ps).map fun x => w x.1 x.2.1 x.2.2).sum =
      AssemblyCost.selectedSum nl ps w := by
  unfold JPEG2000.WideAssembly.records AssemblyCost.selectedSum
  simp only [sum_flat,List.map_map,Function.comp_def]
  simp only [sum_filter,List.range_eq_range']
  rfl

/-- Tier-1 work of one window at real block sizes, for any placement callback and any limits `inner`
left by the nesting rule (`TileDispatch.innerLimits`): at most fifteen
block ceilings more than the serial fold, and never more than one full assembly walk. -/
theorem tier1_work {α β : Type} {L : Limits} (inner : Limits) {p : CompParams}
    (params : WideHeaderBounds.ComponentBounds L p) (wide : Bool) (data : ByteArray) (nl : Nat)
    (ps : AssemblyCost.Store) {P B C S K : Nat} (store : AssemblyCost.StoreBounds ps P B C S K)
    (decode : JPEG2000.WideAssembly.Record → β) (place : α → β → Except Error α) (init : α) :
    let xs := JPEG2000.WideAssembly.records nl ps
    let ran := foldReads inner (fun x => codedBytes x.2.2) decode place xs init
    let serial := commits place (xs.map decode) init
    ((xs.take ran).map (readerCost wide data p)).sum ≤
        ((xs.take serial).map (readerCost wide data p)).sum + 15*AssemblyCost.blockBudget data.size nl S K ∧
      ((xs.take ran).map (readerCost wide data p)).sum ≤
        AssemblyCost.topology nl ps (fun _ _ => AssemblyCost.blockBound data nl) := by
  dsimp only
  have mem : ∀ x ∈ JPEG2000.WideAssembly.records nl ps,
      x.2.2.segments.size ≤ S ∧ AssemblyCost.rangeCount x.2.2 ≤ K := by
    intro x hx
    unfold JPEG2000.WideAssembly.records at hx
    simp only [List.mem_flatMap,List.mem_map,List.mem_filter,Array.mem_toList_iff] at hx
    obtain ⟨r,_,pr,hp,bo,hb,cb,⟨hc,_⟩,rfl⟩ := hx
    exact (((store r).2 pr hp).2 bo hb).2 cb hc
  constructor
  · refine take_extra _ _ _ (fun x hx => ?_) (foldReads_le ..)
    exact Nat.le_trans (AssemblyCost.readerWork_le params wide data _ _ _ nl)
      (AssemblyCost.blockBound_le (mem x hx).1 (mem x hx).2 data nl)
  · refine Nat.le_trans (take_all ..) ?_
    have each (xs : List JPEG2000.WideAssembly.Record) : (xs.map (readerCost wide data p)).sum ≤
        (xs.map fun x => AssemblyCost.blockBound data nl x.2.2).sum := by
      induction xs with
      | nil => exact Nat.le_refl _
      | cons x xs ih =>
        exact Nat.add_le_add (AssemblyCost.readerWork_le params wide data _ _ _ nl) ih
    refine Nat.le_trans (each _) ?_
    rw [records_sum nl ps (fun _ _ => AssemblyCost.blockBound data nl),AssemblyCost.topology_split]
    exact Nat.le_add_left ..

/-- The windows of both precision attempts, abandoned records included, stay inside the
reservation that `ReconstructionCost.component` already makes, for every nonnegative price. -/
theorem tier1_reserved {α₁ α₂ β₁ β₂ : Type} {L : Limits} (inner : Limits) {h : Header} {data : ByteArray} {t : Nat}
    {g : Progression.Layout} {c : Coding} (parsed : Header.parse L data = .ok h)
    (layout : Progression.Layout.ofHeader h t = .ok (g,c)) (a : Option TileCodeBlocks)
    (stores : (ReconstructionCost.storeCaps L).Holds g a) (red : Nat) (i : Fin g.numComps)
    (p : ReconstructionCost.Prices)
    (d₁ : JPEG2000.WideAssembly.Record → β₁) (place₁ : α₁ → β₁ → Except Error α₁) (s₁ : α₁)
    (d₂ : JPEG2000.WideAssembly.Record → β₂) (place₂ : α₂ → β₂ → Except Error α₂) (s₂ : α₂) :
    let xs := JPEG2000.WideAssembly.records ((g.comp i).params.levels-red) (AssemblyCost.selected a i)
    let compact := foldReads inner (fun x => codedBytes x.2.2) d₁ place₁ xs s₁
    let wide := foldReads inner (fun x => codedBytes x.2.2) d₂ place₂ xs s₂
    (((xs.take compact).map (readerCost false data (g.comp i).params)).sum +
      ((xs.take wide).map (readerCost true data (g.comp i).params)).sum) *
        ReconstructionCost.assemblyRate p ≤ (ReconstructionCost.component p L h data g c a red i).2 := by
  have params := (WideHeaderBounds.parsed_component_bounds parsed layout i 0).1
  have one := (tier1_work inner params false data ((g.comp i).params.levels-red) _ (stores i) d₁ place₁ s₁).2
  have two := (tier1_work inner params true data ((g.comp i).params.levels-red) _ (stores i) d₂ place₂ s₂).2
  have both := Nat.le_trans (Nat.add_le_add one two) (Nat.le_of_eq (Nat.two_mul _).symm)
  refine Nat.le_trans (Nat.mul_le_mul both
    (Nat.le_add_right .. : ReconstructionCost.assemblyRate p ≤ ReconstructionCost.workerRate p)) ?_
  unfold ReconstructionCost.component
  exact Nat.le_trans (Nat.le_add_left ..) (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))

/-! ## Components of one tile -/

/-- Components whose reconstruction the window starts: whole windows of `transformWidth L`. -/
def started (L : Limits) (h : Header) (data : ByteArray) (g : Progression.Layout) (c : Coding)
    (a : Option TileCodeBlocks) (red : Nat) : List (Fin g.numComps) :=
  (List.finRange g.numComps).take (windowCalls (transformWidth L) (transformWidth_le L).1
    (fun i => JPEG2000.TileDispatch.component L h data g c a i red) (List.finRange g.numComps))

/-- Component charge of a tile under the window, at the prices of the serial prefix. -/
def tileCharge (p : ReconstructionCost.Prices) (L : Limits) (h : Header) (data : ByteArray)
    (g : Progression.Layout) (c : Coding) (a : Option TileCodeBlocks) (red : Nat) : Nat :=
  if Resources.tileCells g red ≤ L.maxWorkSamples then
    ((started L h data g c a red).map fun i => (ReconstructionCost.component p L h data g c a red i).2+1).sum
  else 0

/-- Ceiling of one component of an admitted tile. -/
def componentLimit (p : ReconstructionCost.Prices) (L : Limits) (n : Nat) : Nat :=
  ReconstructionCost.perComponent p L n (ReconstructionCost.storeCaps L) + (4+47)*p.bytes*L.maxWorkSamples

private theorem loop_charge {α β : Type} (xs : Array α)
    (F : (j : Nat) → α → j < xs.size → Except Error β × Nat) (f : Fin xs.size → Except Error β)
    (w : Fin xs.size → Nat) (value : ∀ i : Fin xs.size, (F i xs[i] i.isLt).1 = f i)
    (cost : ∀ i : Fin xs.size, (F i xs[i] i.isLt).2 = w i) (k j : Nat) (len : k+j = xs.size) (acc : Array β) :
    let rest := (List.finRange xs.size).drop j
    (TileColorPlacement.componentLoop xs F k j len acc).2 =
      ((rest.take (serialCalls f rest)).map fun i => w i+1).sum := by
  induction k generalizing j acc with
  | zero =>
    have : (List.finRange xs.size).drop j = [] := by simp; omega
    simp [TileColorPlacement.componentLoop,this]
  | succ k ih =>
    have hj : j < xs.size := by omega
    have head : (List.finRange xs.size).drop j = ⟨j,hj⟩ :: (List.finRange xs.size).drop (j+1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hj)]
      simp
    have v := value ⟨j,hj⟩
    have n := cost ⟨j,hj⟩
    change (F j xs[j] hj).1 = _ at v
    change (F j xs[j] hj).2 = _ at n
    dsimp only
    rw [head]
    simp only [TileColorPlacement.componentLoop,serialCalls]
    rw [v]
    cases f ⟨j,hj⟩ with
    | error => simp [n]
    | ok z =>
      have := ih (j+1) (by omega) (acc.push z)
      dsimp only at this ⊢
      rw [this]
      simp [n]

private theorem prefix_charge {L : Limits} {h : Header} {data : ByteArray} {t red : Nat}
    {g : Progression.Layout} {c : Coding} (parsed : Header.parse L data = .ok h)
    (layout : Progression.Layout.ofHeader h t = .ok (g,c)) (a : Option TileCodeBlocks)
    (p : ReconstructionCost.Prices) (stores : (ReconstructionCost.storeCaps L).Holds g a) :
    (ReconstructionCost.componentPrefix p L h data g c a red).2 =
      if Resources.tileCells g red ≤ L.maxWorkSamples then
        (((List.finRange g.numComps).take (serialCalls (fun i =>
          JPEG2000.TileDispatch.component L h data g c a i red) (List.finRange g.numComps))).map fun i =>
            (ReconstructionCost.component p L h data g c a red i).2+1).sum
      else 0 := by
  unfold ReconstructionCost.componentPrefix
  cases guard : L.check Assemble.loc .workSamples (Resources.tileCells g red) with
  | error e =>
    rw [ite_eq_right]
    intro ok
    rw [(Limits.check_eq_ok_iff ..).2 ok] at guard
    cases guard
  | ok u =>
    cases u
    have ok : Resources.tileCells g red ≤ L.maxWorkSamples := (Limits.check_eq_ok_iff ..).1 guard
    rw [ite_eq_left ok]
    exact loop_charge g.comps _ (fun i => JPEG2000.TileDispatch.component L h data g c a i red)
      (fun i => (ReconstructionCost.component p L h data g c a red i).2)
      (fun i => (ReconstructionCost.component_le parsed layout a red p _ stores ok i).1)
      (fun _ => rfl) g.numComps 0 rfl #[]

private theorem calls_all {α β : Type} (f : α → Except Error β) (xs : List α) (r : List β)
    (ok : xs.mapM f = .ok r) : serialCalls f xs = xs.length := by
  induction xs generalizing r with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y,hy,ok⟩ := Tier2Equiv.bind_ok ok
    obtain ⟨ys,hys,_⟩ := Tier2Equiv.bind_ok ok
    simp only [serialCalls,hy,ih ys hys,List.length_cons]

private theorem serial_le_window {α β : Type} (w : Nat) (pos : 0 < w) (f : α → Except Error β)
    (xs : List α) : serialCalls f xs ≤ windowCalls w pos f xs := by
  match xs with
  | [] => simp [serialCalls]
  | x :: rest =>
    have short (ys zs : List α) : serialCalls f (ys++zs) ≤ (match ys.mapM f with
        | .error _ => ys.length | .ok _ => ys.length + serialCalls f zs : Nat) := by
      induction ys with
      | nil => simp [pure,Except.pure]
      | cons y ys ih =>
        simp only [List.cons_append,serialCalls,List.mapM_cons]
        cases f y with
        | error => simp [bind,Except.bind]
        | ok b =>
          simp only [bind,Except.bind,pure,Except.pure]
          revert ih
          cases ys.mapM f <;> intro ih <;> simp only [List.length_cons] at ih ⊢ <;> omega
    have split := short ((x::rest).take w) ((x::rest).drop w)
    rw [List.take_append_drop] at split
    rw [windowCalls]
    cases hm : ((x::rest).take w).mapM f with
    | error => rw [hm] at split; exact split
    | ok r =>
      rw [hm] at split
      have := serial_le_window w pos f ((x::rest).drop w)
      dsimp only at split ⊢
      omega
termination_by xs.length
decreasing_by simp; omega

/-- **Component window of one tile.** It charges at least the serial prefix, at most three
component ceilings more, and never more than the serial ceiling of the whole tile. If every
component succeeds, the two charges are equal. -/
theorem tile_work {L : Limits} {h : Header} {data : ByteArray} {t red : Nat}
    {g : Progression.Layout} {c : Coding} (parsed : Header.parse L data = .ok h)
    (layout : Progression.Layout.ofHeader h t = .ok (g,c)) (a : Option TileCodeBlocks)
    (p : ReconstructionCost.Prices) (stores : (ReconstructionCost.storeCaps L).Holds g a) :
    let serial := (ReconstructionCost.componentPrefix p L h data g c a red).2
    let window := tileCharge p L h data g c a red
    serial ≤ window ∧ window ≤ serial + 3*(componentLimit p L data.size+1) ∧
      window ≤ ReconstructionCost.prefixBudget p L data.size (ReconstructionCost.storeCaps L) ∧
      ∀ out, JPEG2000.Decode.centeredTile L h data red t a = .ok out → window = serial := by
  dsimp only
  rw [prefix_charge parsed layout a p stores]
  unfold tileCharge started
  by_cases ok : Resources.tileCells g red ≤ L.maxWorkSamples
  · simp only [ok,↓reduceIte]
    have wide := transformWidth_le L
    have calls := windowCalls_le (transformWidth L) wide.1
      (fun i => JPEG2000.TileDispatch.component L h data g c a i red) (List.finRange g.numComps)
    have least := serial_le_window (transformWidth L) wide.1
      (fun i => JPEG2000.TileDispatch.component L h data g c a i red) (List.finRange g.numComps)
    refine ⟨take_mono _ _ least,?_,Nat.le_trans (take_all ..)
      (ReconstructionCost.all_components parsed layout a p _ stores ok),?_⟩
    · refine take_extra _ _ _ (fun i _ => ?_) (by omega)
      have area := AssemblyCost.native_budget parsed layout a i red
      simp only [ok,↓reduceIte] at area
      have each := (ReconstructionCost.component_le parsed layout a red p _ stores ok i).2
      have := Nat.mul_le_mul_left ((4+47)*p.bytes) area.1
      unfold componentLimit
      omega
    · intro out made
      unfold JPEG2000.Decode.centeredTile at made
      rw [layout] at made
      obtain ⟨gc,eq,made⟩ := Tier2Equiv.bind_ok made
      cases eq
      obtain ⟨s,tile,_⟩ := Tier2Equiv.bind_ok made
      unfold JPEG2000.TileDispatch.tile at tile
      obtain ⟨_,_,tile⟩ := Tier2Equiv.bind_ok tile
      obtain ⟨ps,comps,_⟩ := Tier2Equiv.bind_ok tile
      rw [Parallel.mapFinIdxM_eq g.comps g.numComps rfl
        (fun i => JPEG2000.TileDispatch.component L h data g c a i red)] at comps
      cases all : (List.finRange g.numComps).mapM
          (fun i => JPEG2000.TileDispatch.component L h data g c a i red) with
      | error e => rw [all] at comps; cases comps
      | ok r =>
        have full := calls_all _ _ _ all
        have : windowCalls (transformWidth L) wide.1
            (fun i => JPEG2000.TileDispatch.component L h data g c a i red) (List.finRange g.numComps) =
            serialCalls (fun i => JPEG2000.TileDispatch.component L h data g c a i red)
              (List.finRange g.numComps) := by omega
        rw [this]
  · simp [ok]

/-! ## Tiles read ahead -/

/-- Component charge of a visited tile under the component window, zero when its packets or its
layout are rejected. -/
def visitTile (p : ReconstructionCost.Prices) (L : Limits) (h : Header) (data : ByteArray)
    (red : Nat) (idx : Array (Array Nat)) (v : TileVisit) : Nat :=
  match SegmentHistory.packetStore L h data idx v.tile v.cursor v.passesBefore with
  | .error _ => 0
  | .ok a => match Progression.Layout.ofHeader h v.tile with
    | .error _ => 0
    | .ok (g,c) => tileCharge p L h data g c a red

private theorem serial_visit (p : ReconstructionCost.Prices) (L : Limits) (h : Header)
    (data : ByteArray) (red : Nat) (idx : Array (Array Nat)) (v : TileVisit) :
    ReconstructionCost.visitCharge p L h data red idx v =
      match SegmentHistory.packetStore L h data idx v.tile v.cursor v.passesBefore with
      | .error _ => 0
      | .ok a => match Progression.Layout.ofHeader h v.tile with
        | .error _ => 0
        | .ok (g,c) => (ReconstructionCost.componentPrefix p L h data g c a red).2 := by
  unfold ReconstructionCost.visitCharge SegmentHistory.packetStore
  dsimp only
  cases presentAt h v.tile v.cursor with
  | none => rfl
  | some tp =>
    dsimp only
    cases JPEG2000.Tier2.Headers.headerStreamAt h data tp (idx.getD v.cursor #[]) with
    | error => rfl
    | ok hs =>
      simp only [bind,Except.bind]
      cases JPEG2000.Tier2.Headers.decodeWithStream L h data tp hs v.passesBefore <;> rfl

/-- The component window at one visit, compared with the serial visit. -/
theorem visit_work {L : Limits} {h : Header} {data : ByteArray} (parsed : Header.parse L data = .ok h)
    (p : ReconstructionCost.Prices) (red : Nat) (idx : Array (Array Nat)) (v : TileVisit) :
    let serial := ReconstructionCost.visitCharge p L h data red idx v
    let window := visitTile p L h data red idx v
    serial ≤ window ∧ window ≤ serial + 3*(componentLimit p L data.size+1) ∧
      window ≤ ReconstructionCost.prefixBudget p L data.size (ReconstructionCost.storeCaps L) ∧
      ∀ a out, SegmentHistory.packetStore L h data idx v.tile v.cursor v.passesBefore = .ok a →
        JPEG2000.Decode.centeredTile L h data red v.tile a = .ok out → window = serial := by
  dsimp only
  rw [serial_visit]
  unfold visitTile
  cases store : SegmentHistory.packetStore L h data idx v.tile v.cursor v.passesBefore with
  | error => exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,fun _ _ h => by cases h⟩
  | ok a =>
    dsimp only
    cases layout : Progression.Layout.ofHeader h v.tile with
    | error => exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,fun _ _ _ _ => rfl⟩
    | ok pair =>
      obtain ⟨g,c⟩ := pair
      have caps : (ReconstructionCost.storeCaps L).Holds g a :=
        fun i => SegmentHistory.selected_store_bounds parsed store i.val
      obtain ⟨least,more,cap,same⟩ := tile_work parsed layout a p caps (red := red)
      exact ⟨least,more,cap,fun b out eq made => by cases eq; exact same out made⟩

/-- Colour conversion inside the reconstruction task of a tile read ahead. Its writes to the
output are never made, because placement stays in tile order. -/
def aheadColour (p : ReconstructionCost.Prices) (L : Limits) (h : Header) (data : ByteArray)
    (red : Nat) (idx : Array (Array Nat)) (v : TileVisit) : Nat :=
  match SegmentHistory.packetStore L h data idx v.tile v.cursor v.passesBefore with
  | .error _ => 0
  | .ok a => match Progression.Layout.ofHeader h v.tile with
    | .error _ => 0
    | .ok (g,c) =>
      if Resources.tileCells g red ≤ L.maxWorkSamples then
        match (TileColorPlacement.preColourMeter 0 L h data g c a red).1 with
        | .error _ => 0
        | .ok ps =>
          (TileColorPlacement.sourcesMeter 0 L (c.mctApplies h.siz) ps).2*ReconstructionCost.nativeRate p L +
            (TileColorPlacement.sourcesMeter (ReconstructionCost.colourBytes L) L
              (c.mctApplies h.siz) ps).2*p.bytes
      else 0

/-- The colour step of an admitted tile fits the placement ceiling at any integer price. -/
theorem colour_le {L : Limits} {h : Header} {data : ByteArray} (parsed : Header.parse L data = .ok h)
    {idx : Array (Array Nat)} {t j pb red : Nat} {a : Option TileCodeBlocks}
    (store : SegmentHistory.packetStore L h data idx t j pb = .ok a) {g : Progression.Layout} {c : Coding}
    (layout : Progression.Layout.ofHeader h t = .ok (g,c)) (ok : Resources.tileCells g red ≤ L.maxWorkSamples)
    {ps : Array Spatial} (made : (TileColorPlacement.preColourMeter 0 L h data g c a red).1 = .ok ps)
    (B : Nat) : (TileColorPlacement.sourcesMeter B L (c.mctApplies h.siz) ps).2 ≤ placementBudget B L := by
  obtain ⟨b,origin⟩ := NativeCost.packet_origin parsed store
  obtain ⟨size,cells⟩ := (TileColorPlacement.preColour_work 0 parsed layout origin (red := red)).2 ps made
  have count := (HeaderWork.layout_budget parsed layout).1
  refine Nat.le_trans (TileColorPlacement.sources_work B L (c.mctApplies h.siz) ps).2 ?_
  unfold placementBudget
  rw [size,cells]
  have one := Nat.mul_le_mul (show 20+2*B ≤ 42+3*B by omega) ok
  have two := Nat.mul_le_mul (show 8 ≤ 13+L.maxImageSide by omega) count
  omega

/-- Colour conversion of a tile read ahead fits the native ceiling. -/
theorem aheadColour_le {L : Limits} {h : Header} {data : ByteArray}
    (parsed : Header.parse L data = .ok h) (p : ReconstructionCost.Prices) (red : Nat)
    (idx : Array (Array Nat)) (v : TileVisit) :
    aheadColour p L h data red idx v ≤ ReconstructionCost.nativeBudget p L := by
  unfold aheadColour
  split
  · exact Nat.zero_le _
  rename_i a store
  split
  · exact Nat.zero_le _
  rename_i g c layout
  split
  case isFalse => exact Nat.zero_le _
  rename_i ok
  split
  · exact Nat.zero_le _
  rename_i ps made
  have each := fun B => colour_le parsed store layout ok made B
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (each _)) (Nat.mul_le_mul_right _ (each _))

/-- Everything a tile read ahead can cost, at the unit prices of `NativeCost.measure`: header
selection, geometry, packets, component reconstruction with its own window, and colour. -/
def aheadVisit {L : Limits} {h : Header} {data : ByteArray} (parsed : Header.parse L data = .ok h)
    (red : Nat) (idx : Array (Array Nat)) (v : TileVisit) : Nat :=
  8*HeaderPayload.visitSelection parsed idx v + GeometryInit.aheadWork parsed v.tile +
    NativeCost.visitPackets L h data idx v +
    (visitTile NativeCost.prices L h data red idx v + aheadColour NativeCost.prices L h data red idx v)

/-- Ceiling of one tile read ahead. -/
def aheadLimit (L : Limits) (n : Nat) : Nat := NativeCost.visitBudget L n + GeometryInit.perTile L

/-- A tile read ahead costs at most what one more visited tile adds to the public budget, plus
its geometry, which `GeometryInit.geometryBudget` reserves for the whole grid at once. -/
theorem aheadVisit_le {L : Limits} {h : Header} {data : ByteArray} (parsed : Header.parse L data = .ok h)
    (red : Nat) (idx : Array (Array Nat)) {t j pb : Nat} {v : TileVisit}
    (within : VisitWithin L h data t j pb v) :
    aheadVisit parsed red idx v ≤ aheadLimit L data.size := by
  have a := HeaderPayload.visitSelection_le parsed idx v
  have b := GeometryInit.aheadWork_le parsed v.tile
  have c := NativeCost.visitPackets_le parsed idx within
  have d := (visit_work parsed NativeCost.prices red idx v).2.2.1
  have e := aheadColour_le parsed NativeCost.prices red idx v
  have f : ReconstructionCost.prefixBudget NativeCost.prices L data.size (ReconstructionCost.storeCaps L) +
    ReconstructionCost.nativeBudget NativeCost.prices L = NativeCost.reconstructionLimit L data.size := rfl
  unfold aheadVisit aheadLimit NativeCost.visitBudget
  rw [Nat.mul_add 8]
  omega

private abbrev Dest := Array JPEG2000.NativeOutput.OutputComponent

/-- Tiles whose packets the compiled `withTilesPar` reads: the steps of the sliding window when
it opens, else those of the serial loop on the calling thread. The compiled step
`packetStepPlan` is `packetStep` (`Decode.packetStepPlan_eq`). -/
def tilesRead (L : Limits) (h : Header) (data : ByteArray) (red : Nat) (idx : Array (Array Nat))
    (initial : Dest) : Nat :=
  let tile := JPEG2000.Decode.centeredTile L h data red
  let place := JPEG2000.Decode.placeOut (fun t : JPEG2000.Decode.CenteredTile => t.saturated)
    (fun (dst : Dest) t => JPEG2000.NativeOutput.writeTile L h.siz red t.layout t.coding dst t.sources)
  let grid := List.range (TilePart.numTiles h.siz)
  if (2 ≤ transformWidth L ∧ 2 ≤ TilePart.numTiles h.siz) ∧
      worthTileTask (JPEG2000.Decode.tileSamples h.siz) h.siz.csiz then
    Spec.Parallel.slideAttempts (transformWidth L) (JPEG2000.Decode.packetStep L h data idx)
      (fun job => Task.spawn fun _ => tile job.1 job.2) (fun s job => job.get >>= place s)
      grid (0,0) [] none (initial,0)
  else Spec.Parallel.serialAttempts (JPEG2000.Decode.packetStep L h data idx)
      (fun s job => tile job.1 job.2 >>= place s) grid (0,0) (initial,0)

/-- Packet trace of the grid when no reconstruction stops it: every tile the producer can reach. -/
def producerTrace (L : Limits) (h : Header) (data : ByteArray) : List TileVisit :=
  (measureGrid L h data () (fun _ _ => (.ok () : Except Error Unit)) (fun _ => 0) (fun _ _ => .ok ())).1

/-- The tiles that the compiled window reads beyond the public serial trace, in grid order. -/
def aheadVisits (L : Limits) (data : ByteArray) (red : Nat) : List TileVisit :=
  match PublicPacketWork.prepareTiles L data red with
  | .error _ => []
  | .ok (h,initial) => match NativeCost.ranks L h with
    | .error _ => []
    | .ok idx => ((producerTrace L h data).take (tilesRead L h data red idx initial)).drop
        (PublicPacketWork.measure L data red).1.length

/-- **Tile window.** On an admitted input the tiles read by the compiled decoder are the public
serial visits followed by at most three more. Together they are a prefix of the producer's own
trace, so cursors and cumulative passes are the serial ones, and there are at most `maxTiles`. -/
theorem ahead_trace {L : Limits} {data : ByteArray} {red : Nat} {h : Header} {initial : Dest}
    {idx : Array (Array Nat)} (entry : PublicPacketWork.prepareTiles L data red = .ok (h,initial))
    (indexed : NativeCost.ranks L h = .ok idx) :
    let serial := (PublicPacketWork.measure L data red).1
    let ahead := aheadVisits L data red
    serial ++ ahead = (producerTrace L h data).take (tilesRead L h data red idx initial) ∧
      Trace L h data 0 0 0 (serial ++ ahead) ∧ ahead.length ≤ 3 ∧
      serial.length + ahead.length ≤ TilePart.numTiles h.siz ∧
      serial.length + ahead.length ≤ L.maxTiles := by
  have parsed := (NativeCost.prepared entry).1
  let tile := JPEG2000.Decode.centeredTile L h data red
  let place := fun (dst : Dest) (t : JPEG2000.Decode.CenteredTile) =>
    JPEG2000.NativeOutput.writeTile L h.siz red t.layout t.coding dst t.sources
  have same : (PublicPacketWork.measure L data red).1 =
      (measureGrid L h data initial tile (·.saturated) place).1 := by
    simp only [PublicPacketWork.measure,entry,before,measureTiles_finish,afterRun]
    rfl
  have run := measureGrid_trace parsed initial tile (·.saturated) place
  have all := measureGrid_trace parsed () (fun _ _ => (.ok () : Except Error Unit)) (fun _ => 0) (fun _ _ => .ok ())
  have runLen := measureGrid_length parsed indexed initial tile (·.saturated) place
  have allLen := measureGrid_length parsed indexed () (fun _ _ => (.ok () : Except Error Unit))
    (fun _ => 0) (fun _ _ => .ok ())
  replace allLen : (producerTrace L h data).length = Spec.Parallel.producerAttempts
      (JPEG2000.Decode.packetStep L h data idx) (List.range (TilePart.numTiles h.siz)) (0,0) :=
    allLen.trans (Spec.Parallel.producerAttempts_eq _ _ (fun b _ => ⟨(b.1,b.2+0),rfl⟩) _ _ _).symm
  have reach := Spec.Parallel.serialAttempts_producer (JPEG2000.Decode.packetStep L h data idx)
    (fun s job => tile job.1 job.2 >>= JPEG2000.Decode.placeOut (·.saturated) place s)
    (List.range (TilePart.numTiles h.siz)) (0,0) (initial,0)
  rw [← runLen,← allLen] at reach
  have before := trace_prefix run.1 all.1 reach
  have wide := transformWidth_le L
  have facts : (measureGrid L h data initial tile (·.saturated) place).1.length ≤
        tilesRead L h data red idx initial ∧
      tilesRead L h data red idx initial ≤ (producerTrace L h data).length ∧
      tilesRead L h data red idx initial ≤
        (measureGrid L h data initial tile (·.saturated) place).1.length + 3 := by
    unfold tilesRead
    dsimp only
    split
    · have hc := fun (b : Dest × Nat) (y : Nat × Option TileCodeBlocks) =>
        (rfl : ((Task.spawn fun _ => tile y.1 y.2).get >>= JPEG2000.Decode.placeOut
          (fun t : JPEG2000.Decode.CenteredTile => t.saturated) place b) = (tile y.1 y.2 >>=
            JPEG2000.Decode.placeOut (fun t : JPEG2000.Decode.CenteredTile => t.saturated) place b))
      have up := Spec.Parallel.slideAttempts_le (transformWidth L)
        (JPEG2000.Decode.packetStep L h data idx) (fun job => Task.spawn fun _ => tile job.1 job.2)
        (fun s job => job.get >>= JPEG2000.Decode.placeOut (·.saturated) place s) _ hc
        (List.range (TilePart.numTiles h.siz)) (0,0) (initial,0)
      have low := Spec.Parallel.serial_le_slideAttempts (transformWidth L) wide.1
        (JPEG2000.Decode.packetStep L h data idx) (fun job => Task.spawn fun _ => tile job.1 job.2)
        (fun s job => job.get >>= JPEG2000.Decode.placeOut (·.saturated) place s) _ hc
        (List.range (TilePart.numTiles h.siz)) (0,0) (initial,0)
      have most := Spec.Parallel.slideAttempts_producer (transformWidth L)
        (JPEG2000.Decode.packetStep L h data idx) (fun job => Task.spawn fun _ => tile job.1 job.2)
        (fun s job => job.get >>= JPEG2000.Decode.placeOut (·.saturated) place s)
        (List.range (TilePart.numTiles h.siz)) (0,0) (initial,0)
      replace up := Nat.le_trans up (Nat.add_le_add_right (Nat.le_of_eq runLen.symm) _)
      replace low := Nat.le_trans (Nat.le_of_eq runLen) low
      replace most := Nat.le_trans most (Nat.le_of_eq allLen.symm)
      exact ⟨low,most,Nat.le_trans up (by omega)⟩
    · have eq := runLen
      refine ⟨Nat.le_of_eq eq,?_,Nat.le_trans (Nat.le_of_eq eq.symm) (Nat.le_add_right ..)⟩
      exact Nat.le_trans (Nat.le_of_eq eq.symm) reach
  dsimp only
  have ahead : aheadVisits L data red = ((producerTrace L h data).take
      (tilesRead L h data red idx initial)).drop
        (measureGrid L h data initial tile (·.saturated) place).1.length := by
    simp only [aheadVisits,entry,indexed,same]
  rw [ahead,same]
  have join : (measureGrid L h data initial tile (·.saturated) place).1 ++
      ((producerTrace L h data).take (tilesRead L h data red idx initial)).drop
        (measureGrid L h data initial tile (·.saturated) place).1.length =
      (producerTrace L h data).take (tilesRead L h data red idx initial) := by
    have cut := List.prefix_iff_eq_take.mp before
    conv => rhs; rw [← List.take_append_drop
      (measureGrid L h data initial tile (·.saturated) place).1.length
      ((producerTrace L h data).take (tilesRead L h data red idx initial))]
    rw [List.take_take,Nat.min_eq_left facts.1]
    exact congrArg (· ++ _) cut
  have len := congrArg List.length join
  simp only [List.length_append,List.length_drop,List.length_take] at len ⊢
  have grid : (producerTrace L h data).length ≤ TilePart.numTiles h.siz := all.2.1
  have tiles : TilePart.numTiles h.siz ≤ L.maxTiles := (Resources.parse_within parsed).2.2.1.2.2.2.1
  refine ⟨join,?_,by omega,by omega,by omega⟩
  rw [join]
  exact trace_take all.1 _

/-- Component work that the component window adds inside the tiles of the serial trace. -/
def insideExtra (p : ReconstructionCost.Prices) (L : Limits) (h : Header) (data : ByteArray)
    (red : Nat) (idx : Array (Array Nat)) (vs : List TileVisit) : Nat :=
  (vs.map fun v => visitTile p L h data red idx v - ReconstructionCost.visitCharge p L h data red idx v).sum

private theorem sum_le {α : Type} (xs : List α) (f : α → Nat) (cap : Nat) (h : ∀ x ∈ xs, f x ≤ cap) :
    (xs.map f).sum ≤ xs.length*cap := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

private theorem packet_store {L : Limits} {h : Header} {data : ByteArray} {idx : Array (Array Nat)}
    {t j pb : Nat} {a : Option TileCodeBlocks} {s : Nat × Nat}
    (ps : JPEG2000.Decode.packetStep L h data idx (pb,j) t = .ok ((t,a),s)) :
    SegmentHistory.packetStore L h data idx t j pb = .ok a := by
  unfold JPEG2000.Decode.packetStep at ps
  unfold SegmentHistory.packetStore presentAt
  dsimp only at ps
  cases pick : h.tiles[j]? with
  | none =>
    simp only [pick] at ps
    cases ps
    rfl
  | some tp =>
    simp only [pick] at ps
    by_cases at' : tp.index = t
    · simp only [at',↓reduceIte] at ps ⊢
      obtain ⟨hs,head,ps⟩ := Tier2Equiv.bind_ok ps
      obtain ⟨x,made,ps⟩ := Tier2Equiv.bind_ok ps
      cases ps
      simp only [head,made,bind,Except.bind]
      rfl
    · simp only [at',↓reduceIte] at ps ⊢
      cases ps
      rfl

private theorem recon_extra {L : Limits} {data : ByteArray} {red : Nat} {h : Header} {initial : Dest}
    {idx : Array (Array Nat)} (entry : PublicPacketWork.prepareTiles L data red = .ok (h,initial))
    (indexed : NativeCost.ranks L h = .ok idx) :
    let vs := (PublicPacketWork.measure L data red).1
    (ReconstructionCost.measure NativeCost.prices L data red).2 +
      insideExtra NativeCost.prices L h data red idx vs ≤
        vs.length*NativeCost.reconstructionLimit L data.size := by
  have parsed := (NativeCost.prepared entry).1
  let p := NativeCost.prices
  let vs := (PublicPacketWork.measure L data red).1
  have work := PublicPacketWork.decode_placement_work 0 L data red
  have bytes := PublicPacketWork.decode_placement_work (ReconstructionCost.colourBytes L) L data red
  have native : (PublicPacketWork.measurePlacement 0 L data red).2*ReconstructionCost.nativeRate p L +
      (PublicPacketWork.measurePlacement (ReconstructionCost.colourBytes L) L data red).2*p.bytes ≤
        vs.length*ReconstructionCost.nativeBudget p L := by
    unfold ReconstructionCost.nativeBudget
    rw [Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ work.2.1) (Nat.mul_le_mul_right _ bytes.2.1)
  have tiles := sum_le vs (visitTile p L h data red idx) _
    (fun v _ => (visit_work parsed p red idx v).2.2.1)
  have split : ∀ xs : List TileVisit, (xs.map (ReconstructionCost.visitCharge p L h data red idx)).sum +
      insideExtra p L h data red idx xs = (xs.map (visitTile p L h data red idx)).sum := by
    intro xs
    induction xs with
    | nil => rfl
    | cons v xs ih =>
      have := (visit_work parsed p red idx v).1
      simp only [insideExtra,List.map_cons,List.sum_cons] at ih ⊢
      omega
  have value : (ReconstructionCost.measure p L data red).2 =
      (vs.map (ReconstructionCost.visitCharge p L h data red idx)).sum +
        ((PublicPacketWork.measurePlacement 0 L data red).2*ReconstructionCost.nativeRate p L +
          (PublicPacketWork.measurePlacement (ReconstructionCost.colourBytes L) L data red).2*p.bytes) := by
    have ranks : (if h.ppm.segments.isEmpty then pure #[] else
      JPEG2000.Tier2.Headers.ppmChunkIndex L h) = .ok idx := indexed
    simp only [ReconstructionCost.measure,entry,ranks]
    rfl
  have limit : NativeCost.reconstructionLimit L data.size = ReconstructionCost.prefixBudget p L data.size
    (ReconstructionCost.storeCaps L) + ReconstructionCost.nativeBudget p L := rfl
  have joined := split vs
  dsimp only
  change (ReconstructionCost.measure p L data red).2 + insideExtra p L h data red idx vs ≤ vs.length*_
  rw [value,limit,Nat.mul_add]
  omega

/-! ## The public decoder -/

/-- Work that the parallel decoder can do and the serial one does not: components started past
the first error of a visited tile, and whole tiles read ahead of it. -/
def extra (L : Limits) (data : ByteArray) (red : Nat) : Nat :=
  match parsed : Header.parse L data with
  | .error _ => 0
  | .ok h => match NativeCost.ranks L h with
    | .error _ => 0
    | .ok idx => insideExtra NativeCost.prices L h data red idx (PublicPacketWork.measure L data red).1 +
        ((aheadVisits L data red).map (aheadVisit parsed red idx)).sum

private theorem one_excess (p : ReconstructionCost.Prices) {L : Limits} {h : Header} {data : ByteArray}
    (parsed : Header.parse L data = .ok h) (red : Nat) (idx : Array (Array Nat)) (vs : List TileVisit)
    (passed : ∀ pre v vs', vs = pre ++ v :: vs' → vs' ≠ [] →
      visitTile p L h data red idx v = ReconstructionCost.visitCharge p L h data red idx v) :
    insideExtra p L h data red idx vs ≤ 3*(componentLimit p L data.size+1) := by
  induction vs with
  | nil => exact Nat.zero_le _
  | cons v vs ih =>
    have here := (visit_work parsed p red idx v).2.1
    simp only [insideExtra,List.map_cons,List.sum_cons] at ih ⊢
    cases vs with
    | nil => simp only [List.map_nil,List.sum_nil]; omega
    | cons w vs =>
      have := passed [] v (w::vs) rfl (by simp)
      have := ih (fun pre u us eq more => passed (v::pre) u us (by rw [eq]; rfl) more)
      omega

/-- Every visit of a trace keeps the pointwise facts at its own cursors. -/
theorem trace_mem {L : Limits} {h : Header} {data : ByteArray} {t j pb vs}
    (tr : Trace L h data t j pb vs) : ∀ v ∈ vs, ∃ t j pb, VisitWithin L h data t j pb v := by
  induction tr with
  | stop => intro v hv; cases hv
  | next within _ ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨_,_,_,within⟩
    · exact ih v hv

/-- **S3 for the parallel decoder, native output.** `serial` is the public serial work that
`PublicAPI.codestream_resources` bounds.

* The windows add at most three components and at most three tiles, at the ceilings of the caller's
  limits. They add nothing to a successful decode.
* Serial and extra work together stay below the closed serial budget, except for the geometry of
  at most three tiles, because `GeometryInit.geometryBudget` is one figure for the whole grid.

The block window adds nothing here, by `tier1_reserved`. -/
theorem codestream_work (L : Limits) (data : ByteArray) (red : Nat) :
    let serial := (NativeCost.measure L data red).2
    let more := extra L data red
    let ahead := (aheadVisits L data red).length
    ahead ≤ 3 ∧
      more ≤ 3*(componentLimit NativeCost.prices L data.size+1) + ahead*aheadLimit L data.size ∧
      serial + more ≤ NativeCost.budget L data.size + 3*GeometryInit.perTile L ∧
      ∀ img, decodeCodestream L data red = .ok img → more = 0 := by
  have base := (NativeCost.decode_work L data red).2.2.2.1
  have none (h : extra L data red = 0) (n : (aheadVisits L data red).length = 0) :
      (aheadVisits L data red).length ≤ 3 ∧
      extra L data red ≤ 3*(componentLimit NativeCost.prices L data.size+1) +
        (aheadVisits L data red).length*aheadLimit L data.size ∧
      (NativeCost.measure L data red).2 + extra L data red ≤
        NativeCost.budget L data.size + 3*GeometryInit.perTile L ∧
      ∀ img, decodeCodestream L data red = .ok img → extra L data red = 0 := by
    rw [h]
    exact ⟨by omega,Nat.zero_le _,Nat.le_trans base (Nat.le_add_right ..),fun _ _ => rfl⟩
  dsimp only
  cases entry : PublicPacketWork.prepareTiles L data red with
  | error e =>
    have va : aheadVisits L data red = [] := by simp only [aheadVisits,entry]
    have vs : (PublicPacketWork.measure L data red).1 = [] := by
      simp only [PublicPacketWork.measure,entry,before]
    refine none ?_ (by rw [va]; rfl)
    unfold extra
    split
    · rfl
    · split
      · rfl
      · simp [va,vs,insideExtra]
  | ok pair =>
    obtain ⟨h,initial⟩ := pair
    have parsed := (NativeCost.prepared entry).1
    cases indexed : NativeCost.ranks L h with
    | error e =>
      refine none ?_ (by simp only [aheadVisits,entry,indexed]; rfl)
      unfold extra
      split
      · rfl
      · rename_i h' p'
        cases parsed.symm.trans p'
        simp only [indexed]
    | ok idx =>
      let tile := JPEG2000.Decode.centeredTile L h data red
      let place := fun (dst : Dest) (t : JPEG2000.Decode.CenteredTile) =>
        JPEG2000.NativeOutput.writeTile L h.siz red t.layout t.coding dst t.sources
      have run : PublicPacketWork.measure L data red =
          afterRun (measureGrid L h data initial tile (·.saturated) place)
            (fun s => pure ⟨h,red,s.1.map .native,s.2.2.1⟩) := by
        simp only [PublicPacketWork.measure,entry,before,measureTiles_finish]
        rfl
      have same : (PublicPacketWork.measure L data red).1 =
          (measureGrid L h data initial tile (·.saturated) place).1 := by rw [run]; rfl
      have equal : ∀ pre v vs', (PublicPacketWork.measure L data red).1 = pre ++ v :: vs' →
          (vs' ≠ [] ∨ ∃ z, (measureGrid L h data initial tile (·.saturated) place).2 = .ok z) →
          visitTile NativeCost.prices L h data red idx v =
            ReconstructionCost.visitCharge NativeCost.prices L h data red idx v := by
        intro pre v vs' eq passed
        obtain ⟨a,s,out,ps,made⟩ := trace_reconstructed parsed indexed (same.symm.trans eq) passed
        have store : SegmentHistory.packetStore L h data idx v.tile v.cursor v.passesBefore = .ok a :=
          packet_store ps
        exact (visit_work parsed NativeCost.prices red idx v).2.2.2 a out store made
      obtain ⟨_,tr,three,grid,tiles⟩ := ahead_trace entry indexed
      have inside := one_excess NativeCost.prices parsed red idx (PublicPacketWork.measure L data red).1
        (fun pre v vs' eq more => equal pre v vs' eq (.inl more))
      have value : extra L data red = insideExtra NativeCost.prices L h data red idx
          (PublicPacketWork.measure L data red).1 +
            ((aheadVisits L data red).map (aheadVisit parsed red idx)).sum := by
        unfold extra
        split
        · rename_i p'; cases parsed.symm.trans p'
        · rename_i h' p'
          cases parsed.symm.trans p'
          simp only [indexed]
      have each := sum_le (aheadVisits L data red) (aheadVisit parsed red idx) (aheadLimit L data.size)
        (fun v hv => by
          obtain ⟨_,_,_,within⟩ := trace_mem tr v (List.mem_append_right _ hv)
          exact aheadVisit_le parsed red idx within)
      refine ⟨three,?_,?_,?_⟩
      · rw [value]; exact Nat.add_le_add inside each
      · have fit := NativeCost.decode_work_extra L data red (insideExtra NativeCost.prices L h data red idx
          (PublicPacketWork.measure L data red).1) (recon_extra entry indexed)
        have more := NativeCost.prefixBudget_add L data.size (PublicPacketWork.measure L data red).1.length
          (aheadVisits L data red).length
        have cap := NativeCost.prefix_mono L data.size tiles
        have geom := Nat.mul_le_mul_right (GeometryInit.perTile L) three
        unfold aheadLimit at each
        rw [Nat.mul_add] at each
        rw [value]
        unfold NativeCost.budget
        omega
      · intro img ok
        have out := (PublicPacketWork.decode_packet_work L data red).1
        rw [ok,run] at out
        have good : ∃ z, (measureGrid L h data initial tile (·.saturated) place).2 = .ok z := by
          cases g : (measureGrid L h data initial tile (·.saturated) place).2 with
          | ok z => exact ⟨z,rfl⟩
          | error e => simp only [afterRun,g] at out; cases out
        have full := ((measureGrid_trace parsed initial tile (·.saturated) place).2.2 _ good.choose_spec).1
        rw [← same] at full
        have nil : aheadVisits L data red = [] := List.eq_nil_of_length_eq_zero (by omega)
        have zero : insideExtra NativeCost.prices L h data red idx (PublicPacketWork.measure L data red).1 = 0 := by
          unfold insideExtra
          refine Nat.le_zero.mp (Nat.le_trans (sum_le _ _ 0 fun v hv => ?_) (by simp))
          obtain ⟨pre,vs',eq⟩ := List.append_of_mem hv
          have := equal pre v vs' eq (.inr good)
          omega
        rw [value,nil,zero]
        rfl

/-- The native API with its diagnostics. Texts are those of the serial outcome: a text built by a
tile read ahead and then dropped is not in this figure. `storage` is the total allocated over the
run; `ParallelStorage` bounds what is alive at once. -/
theorem native_work (L : Limits) (data : ByteArray) (red : Nat) :
    let m := PublicAPI.measureNative L data red
    let limit := PublicAPI.nativeBudget L data.size + 3*GeometryInit.perTile L
    m.work + extra L data red ≤ limit ∧ m.storage + extra L data red ≤ limit := by
  have work := (codestream_work L data red).2.2.1
  obtain ⟨w,s,r⟩ := PublicAPI.nativeDiagnostics_bound L data red
  simp only [PublicAPI.measureNative,PublicAPI.nativeBudget]
  constructor <;> omega

/-- **S3 for the parallel decoder, image output.** The parallel default costs at most the public
serial budget plus the geometry of three tiles, and exactly the serial figure on success. -/
theorem decode_work (L : Limits) (data : ByteArray) (opts : DecodeOptions) :
    let m := PublicAPI.measure L data opts
    let limit := PublicAPI.budget L data.size + 3*GeometryInit.perTile L
    m.work + extra L data opts.reduce ≤ limit ∧ m.storage + extra L data opts.reduce ≤ limit ∧
      ∀ img, JPEG2000.decode L data opts = .ok img → extra L data opts.reduce = 0 := by
  obtain ⟨_,_,work,zero⟩ := codestream_work L data opts.reduce
  obtain ⟨w,s,r⟩ := PublicAPI.diagnostics_bound L data opts
  have map := (JPEG2000.Spec.ColorResources.MappingPrefix.image_mapping_work L data opts).2
  have shown := (JPEG2000.Spec.ColorResources.DisplayPrefix.display_work L data opts).2
  refine ⟨?_,?_,?_⟩
  · simp only [PublicAPI.measure,PublicAPI.budget,PublicAPI.sourceCharge,PublicAPI.sourceBudget]
    omega
  · simp only [PublicAPI.measure,PublicAPI.budget,PublicAPI.sourceCharge,PublicAPI.sourceBudget]
    omega
  · intro img ok
    cases native : decodeCodestream L data opts.reduce with
    | ok d => exact zero d native
    | error e =>
      by_cases fit : opts.reduce ≤ L.maxDecompLevels
      · rw [((PublicAPI.trace_stages (data := data) fit).1 e native).1] at ok
        cases ok
      · rw [(PublicAPI.reduction_refusal (data := data) (Nat.lt_of_not_ge fit)).1] at ok
        cases ok

end JPEG2000.Spec.Resources.ParallelWork
