import Spec.LenientHeader
import Spec.Resources.BlockPasses
import Spec.Resources.PacketPrefix

/-!
# The packet log of a lenient tile
(Plan.md §3 rule 3, §4 theorems S3 and S5; T.800 B.9, B.10, B.12)

`Resources.PacketTraversal.measureStream` logs the packets that a tile visits, up to and including
the first bad one. The lenient decoder visits exactly these packets: it differs from the strict one
only in what it does afterwards. So the bounds of the log hold for it on every outcome.

* `loop_log`: the lenient packet loop ends or stops at the packet where the logged loop does, and
  the state it stops with is the state before that packet.
* `tilePackets_log`: a returned store is a `PartialStore`, with the passes of the log, and an error
  is the error of the log.
* `partial_blockPasses`: no code-block of such a store has more than `maxPassesPerCodeBlock` passes.
-/

namespace JPEG2000.Spec.Lenient

open JPEG2000 JPEG2000.Lenient Header TilePart JPEG2000.Progression JPEG2000.Tier2.Packet
open JPEG2000.Tier2.Headers (HeaderStream headerStreamAt)
open Resources
open Resources.PacketTraversal

private theorem set_same {α : Type} {xs : Array α} {i : Nat} {x : α} (h : xs[i]? = some x) :
    xs.setIfInBounds i x = xs := by
  apply Array.ext_getElem?
  intro j
  rw [Array.getElem?_setIfInBounds]
  split
  · rename_i e
    subst e
    split
    · exact h.symm
    · rename_i no
      rw [Array.getElem?_eq_none (by omega)]
  · rfl

/-- One packet: the same outcome as the logged step, and after an error the state before it. -/
theorem step_log (L : Limits) (c : Coding) (base : Array (Array Nat)) (same : Bool) (pb : Nat)
    (s : LoopState) (p : PacketId) :
    match Lenient.packetStep L c base same pb s p with
    | .ok z => PacketTraversal.packetStep L c base same pb s p = .ok z
    | .error (e, z) => PacketTraversal.packetStep L c base same pb s p = .error e ∧ z = s := by
  unfold Lenient.packetStep PacketTraversal.packetStep
  dsimp only
  cases sel : s.precs[((base.getD p.comp #[]).getD p.res 0) + p.prec]? with
  | none => exact ⟨rfl, rfl⟩
  | some st =>
    have back : ({ s with precs := (s.precs.setIfInBounds (((base.getD p.comp #[]).getD p.res 0) + p.prec)
        default).setIfInBounds (((base.getD p.comp #[]).getD p.res 0) + p.prec) st } : LoopState) = s := by
      rw [Array.setIfInBounds_setIfInBounds, set_same sel]
    dsimp only
    cases decodePacket L c.sop c.eph s.seq p.layer st same s.hdr s.body with
    | error => exact ⟨rfl, back⟩
    | ok q =>
      obtain ⟨st', info, hdr, body⟩ := q
      simp only [bind, Except.bind]
      cases L.check JPEG2000.Tier2.Packet.loc .codingPasses (pb + (s.passes + info.newPasses)) with
      | error => exact ⟨rfl, back⟩
      | ok => rfl

/-- The lenient callback at a physical position. -/
def visitPacket (L : Limits) (c : Coding) (base : Array (Array Nat)) (same : Bool) (pb : Nat)
    (s : LoopState) (p : Position) : Except (Error × LoopState) LoopState :=
  if p.previous.any (·.contains p.packet) then pure s else Lenient.packetStep L c base same pb s p.packet

/-- **The lenient loop follows the log.** On success both end in the same state. Otherwise the log
has the same first error, and the kept state follows from the packets before it: it has the passes
of the log and one packet less than the log has attempts. -/
theorem loop_log (L : Limits) (c : Coding) (base : Array (Array Nat)) (same : Bool) (pb : Nat)
    (ps : List Position) (s : LoopState) :
    let log := walk (PacketTraversal.packetStep L c base same pb) ps s
    match ps.foldlM (visitPacket L c base same pb) s with
    | .ok z => log.2 = .ok z ∧
        ps.foldlM (dispatch (PacketTraversal.packetStep L c base same pb)) s = .ok z ∧
        z.passes = s.passes + passSum log.1 ∧ z.seq = s.seq + attempts log.1
    | .error (e, z) => log.2 = .error e ∧
        (∃ pre, pre <+: ps ∧
          pre.foldlM (dispatch (PacketTraversal.packetStep L c base same pb)) s = .ok z) ∧
        z.passes = s.passes + passSum log.1 ∧ z.seq + 1 = s.seq + attempts log.1 := by
  induction ps generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.foldlM_cons]
    by_cases skip : p.previous.any (·.contains p.packet) = true
    · have a : visitPacket L c base same pb s p = .ok s := by unfold visitPacket; rw [ite_eq_left skip]; rfl
      have b : dispatch (PacketTraversal.packetStep L c base same pb) s p = .ok s := by
        unfold dispatch; rw [ite_eq_left skip]; rfl
      simp only [walk, skip, ↓reduceIte]
      rw [a, b]
      specialize ih s
      simp only [bind, Except.bind]
      generalize ps.foldlM (visitPacket L c base same pb) s = out at ih
      cases out with
      | ok z => simpa [PacketTraversal.prepend, passSum, attempts, PacketAction.passes,
          PacketAction.attempted] using ih
      | error q =>
        obtain ⟨e, z⟩ := q
        obtain ⟨h1, ⟨pre, sub, run⟩, h3⟩ := ih
        refine ⟨by simpa [PacketTraversal.prepend] using h1,
          ⟨p :: pre, List.cons_prefix_cons.2 ⟨rfl, sub⟩, by rw [List.foldlM_cons, b]; exact run⟩, ?_⟩
        simpa [PacketTraversal.prepend, passSum, attempts, PacketAction.passes,
          PacketAction.attempted] using h3
    · have a : visitPacket L c base same pb s p = Lenient.packetStep L c base same pb s p.packet := by
        unfold visitPacket; rw [ite_eq_right skip]
      have b : dispatch (PacketTraversal.packetStep L c base same pb) s p =
          PacketTraversal.packetStep L c base same pb s p.packet := by
        unfold dispatch; rw [ite_eq_right skip]
      have one := step_log L c base same pb s p.packet
      simp only [walk, skip]
      rw [a, b]
      cases hs : Lenient.packetStep L c base same pb s p.packet with
      | error q =>
        obtain ⟨e, z⟩ := q
        rw [hs] at one
        obtain ⟨strict, rfl⟩ := one
        rw [strict]
        exact ⟨rfl, ⟨[], List.nil_prefix, rfl⟩, by simp [passSum, PacketAction.passes],
          by simp [attempts, PacketAction.attempted]⟩
      | ok z =>
        rw [hs] at one
        rw [one]
        obtain ⟨_, _, info, _, _, _, _, passes, seq, _⟩ := packetStep_passes one
        specialize ih z
        simp only [bind, Except.bind]
        generalize ps.foldlM (visitPacket L c base same pb) z = out at ih
        cases out with
        | ok w =>
          obtain ⟨h1, h2, h3, h4⟩ := ih
          refine ⟨by simpa [PacketTraversal.prepend] using h1, h2, ?_, ?_⟩ <;>
            simp only [Bool.false_eq_true, ↓reduceIte, PacketTraversal.prepend, passSum, attempts,
              List.map_cons, List.sum_cons, List.countP_cons, PacketAction.passes,
              PacketAction.attempted] at h3 h4 ⊢ <;> omega
        | error q =>
          obtain ⟨e, w⟩ := q
          obtain ⟨h1, ⟨pre, sub, run⟩, h3, h4⟩ := ih
          refine ⟨by simpa [PacketTraversal.prepend] using h1,
            ⟨p :: pre, List.cons_prefix_cons.2 ⟨rfl, sub⟩, by
              rw [List.foldlM_cons, b, one]; exact run⟩, ?_, ?_⟩ <;>
            simp only [Bool.false_eq_true, ↓reduceIte, PacketTraversal.prepend, passSum, attempts,
              List.map_cons, List.sum_cons, List.countP_cons, PacketAction.passes,
              PacketAction.attempted] at h3 h4 ⊢ <;> omega

private theorem lift_step {α β : Type} (a : α) (k : α → LM β) (r : Report) :
    ((liftM (Except.ok a : Except Error α) : LM α) >>= k) r = k a r := rfl

private theorem lift_stop {α β : Type} (e : Error) (k : α → LM β) (r : Report) :
    ((liftM (Except.error e : Except Error α) : LM α) >>= k) r = .error e := rfl

/-- **Packets of a lenient tile, every outcome.** `measureStream` is the log of the packets it
visits. A returned store is that of a finished or stopped loop and has the passes of the log. An
error is the error at which the log ends. -/
theorem tilePackets_log {L : Limits} {h : Header} {data : ByteArray} (facts : HeaderFacts L data h)
    (tp : TileParams) (hs : Option HeaderStream) (pb : Nat) (r : Report) :
    let log := measureStream L h data tp hs pb
    match tilePackets L h data tp hs pb r with
    | .ok (t, _) => PartialStore L h data tp hs pb t ∧ t.passes = passSum log.1 ∧
        t.packets ≤ attempts log.1
    | .error e => log.2 = .error e := by
  unfold tilePackets measureStream
  cases layout : Layout.ofHeader h tp.index with
  | error => simp only [lift_stop, before]
  | ok gc =>
  obtain ⟨g, c⟩ := gc
  have wf := facts.wf layout
  have work : (Index.build g).work g (volumes g c.progression c.poc) =
      iterationWork g c.progression c.poc := by rw [iterationWork_eq_idx]; rfl
  simp only [lift_step, before]
  rw [work]
  cases quota : L.check JPEG2000.Tier2.Packet.loc .packets (iterationWork g c.progression c.poc) with
  | error => simp only [lift_stop]
  | ok u =>
  cases u
  simp only [lift_step]
  cases init : initPrecincts L g with
  | error => simp only [lift_stop]
  | ok q =>
  obtain ⟨precs, base, spans⟩ := q
  simp only [lift_step]
  cases input : tileData data tp.tile with
  | error => simp only [lift_stop]
  | ok q =>
  obtain ⟨buf, parts⟩ := q
  simp only [lift_step]
  have start : ({ precs, hdr := (match hs with
      | some s => Bytes.Reader.ofByteArray s.bytes .tier2
      | none => Bytes.Reader.ofByteArray buf .tier2), body := Bytes.Reader.ofByteArray buf .tier2 } :
      LoopState) = firstState precs buf hs := by cases hs <;> rfl
  have same : (hs.map (·.bytes)).isNone = hs.isNone := by cases hs <;> rfl
  have fold (a : LoopState) : forPackets g c.progression c.poc
      (Lenient.packetStep L c base hs.isNone pb) a = (schedule g [] (volumes g c.progression c.poc)).foldlM
        (visitPacket L c base hs.isNone pb) a := forPackets_fold g wf _ _ _ a
  rw [← forPackets_eq_idx, fold]
  erw [start]
  rw [same]
  have follow := loop_log L c base hs.isNone pb (schedule g [] (volumes g c.progression c.poc))
    (firstState precs buf hs)
  dsimp only at follow
  have store {s : LoopState} {pre} (sub : pre <+: schedule g [] (volumes g c.progression c.poc))
      (run : pre.foldlM (dispatch (PacketTraversal.packetStep L c base hs.isNone pb))
        (firstState precs buf hs) = .ok s) :
      PartialStore L h data tp hs pb (collect tp.index spans parts buf.size hs.isNone s) :=
    ⟨g, c, precs, base, spans, buf, parts, s,
      ⟨layout, quota, init, input, pre, sub, by rw [same]; exact run⟩, rfl, rfl, rfl⟩
  generalize (schedule g [] (volumes g c.progression c.poc)).foldlM
    (visitPacket L c base hs.isNone pb) (firstState precs buf hs) = out at follow
  have zero : (firstState precs buf hs).passes = 0 ∧ (firstState precs buf hs).seq = 0 := ⟨rfl, rfl⟩
  cases out with
  | ok z =>
    obtain ⟨_, run, passes, seq⟩ := follow
    have result : PartialStore L h data tp hs pb (collect tp.index spans parts buf.size hs.isNone z) ∧
        z.passes = passSum (walk (PacketTraversal.packetStep L c base hs.isNone pb)
          (schedule g [] (volumes g c.progression c.poc)) (firstState precs buf hs)).1 ∧
        z.seq ≤ attempts (walk (PacketTraversal.packetStep L c base hs.isNone pb)
          (schedule g [] (volumes g c.progression c.poc)) (firstState precs buf hs)).1 :=
      ⟨store (List.prefix_refl _) run, by omega, by omega⟩
    unfold stopAt Lenient.attempt
    dsimp only
    cases check : checkConsumed tp hs (collect tp.index spans parts buf.size hs.isNone z) with
    | ok t =>
      have : t = collect tp.index spans parts buf.size hs.isNone z := by
        unfold checkConsumed at check
        repeat' split at check
        all_goals cases check
        all_goals rfl
      subst this
      exact result
    | error e =>
      have : e.isLimit = false := by
        unfold checkConsumed at check
        repeat' split at check
        all_goals cases check
        all_goals rfl
      simp only [this, Bool.false_eq_true, ↓reduceIte]
      exact result
  | error q =>
    obtain ⟨e, z⟩ := q
    obtain ⟨bad, ⟨pre, sub, run⟩, passes, seq⟩ := follow
    unfold stopAt
    dsimp only
    by_cases limit : e.isLimit = true
    · simp only [limit, ↓reduceIte, afterRun]
      rw [bad]; rfl
    · simp only [limit, Bool.false_eq_true, ↓reduceIte]
      exact ⟨store sub run, by simp only [afterRun, collect]; omega,
        by simp only [afterRun, collect]; omega⟩

/-- **Passes per code-block.** `maxPassesPerCodeBlock` bounds every code-block of a finished or
stopped packet loop. -/
theorem partial_blockPasses {L : Limits} {h : Header} {data : ByteArray} {tp : TileParams}
    {hs : Option HeaderStream} {pb : Nat} {t : TileCodeBlocks}
    (kept : PartialStore L h data tp hs pb t) :
    ∀ b ∈ t.blocks, b.block.numPasses ≤ L.maxPassesPerCodeBlock := by
  obtain ⟨g, c, precs, base, spans, buf, parts, s, reached, _, _, comps⟩ := kept
  refine BlockPasses.store_within (reached.invariant (fun s => ∀ st ∈ s.precs,
    BlockPasses.PrecWithin L.maxPassesPerCodeBlock st) ?_
    (BlockPasses.initPrecincts_within _ reached.init)) comps
  intro a p b hb step
  unfold PacketTraversal.packetStep at step
  dsimp only at step
  split at step
  · rename_i st sel
    obtain ⟨⟨st', info, hdr, body⟩, read, step⟩ := bind_ok step
    obtain ⟨_, _, step⟩ := bind_ok step
    cases step
    have next := BlockPasses.decodePacket_within (hb _ (Array.mem_of_getElem? sel)) read
    intro x hx
    rcases Array.mem_or_eq_of_mem_setIfInBounds hx with hx | rfl
    · rcases Array.mem_or_eq_of_mem_setIfInBounds hx with hx | rfl
      · exact hb x hx
      · intro bs hbs; simp [default] at hbs
    · exact next
  · cases step

end JPEG2000.Spec.Lenient
