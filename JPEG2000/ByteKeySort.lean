module

public import Init.Data.Array.Perm
public import Init.Data.UInt
import all Init.Data.Array.InsertionSort

/-!
# Sorting byte keys by counting
(Plan.md §3 rule 3, §8.7; T.800 A.7.3, A.7.5)

Task 9.3d. The keys of an array after the core insertion sort are its keys in counting order
(`sorted_keys`), which takes linear time to compute. `TilePart.sortUniqueFast` uses this to find a
repeated `Zppt`, `Zplt`, `Ztlm` or `Zppm` without sorting.
-/

namespace JPEG2000.ByteKeySort

/-! ## Counting -/

/-- The number of elements for each value of a byte key. -/
@[expose] public def keyCounts {α : Type} (key : α → UInt8) (xs : Array α) : Array Nat :=
  xs.foldl (fun t x => t.modify (key x).toNat (· + 1)) (Array.replicate 256 0)

/-- The byte keys of an array in increasing order. -/
@[expose] public def countedKeys {α : Type} (key : α → UInt8) (xs : Array α) : List UInt8 :=
  let t := keyCounts key xs
  (List.range 256).flatMap fun v => List.replicate (t.getD v 0) v.toUInt8

private theorem keyCounts_getD {α : Type} (key : α → UInt8) (xs : Array α) (z : UInt8) :
    (keyCounts key xs).getD z.toNat 0 = (xs.toList.map key).count z := by
  unfold keyCounts
  rw [← Array.foldl_toList]
  have go (l : List α) (t : Array Nat) (ht : t.size = 256) :
      (l.foldl (fun t x => t.modify (key x).toNat (· + 1)) t).getD z.toNat 0 =
        t.getD z.toNat 0 + (l.map key).count z := by
    induction l generalizing t with
    | nil => simp
    | cons x l ih =>
      rw [List.foldl_cons, ih _ (by simpa using ht), List.map_cons, List.count_cons]
      have hz : z.toNat < t.size := by have := z.toNat_lt; omega
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
      by_cases e : key x = z
      · simp [e, hz]; omega
      · have : (key x).toNat ≠ z.toNat := fun h => e (UInt8.toNat_inj.mp h)
        simp [e, this]
  rw [go _ _ (by simp)]
  simp [Array.getD_eq_getD_getElem?, z.toNat_lt]

private theorem countedKeys_perm {α : Type} (key : α → UInt8) (xs : Array α) :
    (countedKeys key xs).Perm (xs.toList.map key) := by
  rw [List.perm_iff_count]
  intro z
  unfold countedKeys
  dsimp only
  have go (n : Nat) (hn : n ≤ 256) :
      ((List.range n).flatMap fun v =>
        List.replicate ((keyCounts key xs).getD v 0) v.toUInt8).count z =
        if z.toNat < n then (keyCounts key xs).getD z.toNat 0 else 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.count_append, ih (by omega)]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_replicate]
      have val : (n.toUInt8).toNat = n := by simp; omega
      by_cases e : z.toNat = n
      · have : n.toUInt8 = z := UInt8.toNat_inj.mp (by omega)
        simp [e, this]
      · have : ¬ n.toUInt8 = z := fun h => e (by rw [← h]; exact val)
        simp only [beq_iff_eq, this, ↓reduceIte, Nat.add_zero]
        by_cases l : z.toNat < n
        · simp [l, Nat.lt_succ_of_lt l]
        · have : ¬ z.toNat < n + 1 := by omega
          simp [l, this]
  rw [go 256 (Nat.le_refl _)]
  simp only [show z.toNat < 256 from z.toNat_lt, ↓reduceIte]
  exact keyCounts_getD ..

private theorem countedKeys_sorted {α : Type} (key : α → UInt8) (xs : Array α) :
    (countedKeys key xs).Pairwise (· ≤ ·) := by
  unfold countedKeys
  dsimp only
  rw [List.pairwise_flatMap]
  refine ⟨fun a _ => ?_, ?_⟩
  · rw [List.pairwise_replicate]; exact .inr (UInt8.le_refl _)
  · refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro a b ha hb ab x hx y hy
    rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy, UInt8.le_iff_toNat_le]
    have := List.mem_range.mp ha; have := List.mem_range.mp hb
    simp; omega

/-! ## Insertion sort sorts -/

/-- The key at an index, as a number (0 outside the array). -/
private def keyAt {α : Type} (key : α → UInt8) (xs : Array α) (i : Nat) : Nat :=
  (xs[i]?.map fun x => (key x).toNat).getD 0

private theorem keyAt_eq {α : Type} (key : α → UInt8) (xs : Array α) {i : Nat} (h : i < xs.size) :
    keyAt key xs i = (key xs[i]).toNat := by simp [keyAt, h]

private theorem swapLoop_spec {α : Type} (key : α → UInt8) (m : Nat) :
    ∀ (j : Nat) (xs : Array α) (h : j < xs.size), j ≤ m →
      (∀ a b, a < b → b ≤ m → b ≠ j → keyAt key xs a ≤ keyAt key xs b) → m < xs.size →
      let r := Array.insertionSort.swapLoop (fun a b => decide (key a < key b)) xs j h
      r.Perm xs ∧ ∀ a b, a < b → b ≤ m → keyAt key r a ≤ keyAt key r b
  | 0, xs, _, _, inv, _ => by
    rw [Array.insertionSort.swapLoop]
    exact ⟨.refl _, fun a b ab bm => inv a b ab bm (by omega)⟩
  | j + 1, xs, h, jm, inv, hm => by
    rw [Array.insertionSort.swapLoop]
    dsimp only
    have kj := keyAt_eq key xs (Nat.lt_of_succ_lt h)
    have kj' := keyAt_eq key xs h
    split
    · rename_i lt
      have lt : keyAt key xs (j + 1) < keyAt key xs j := by
        rw [kj, kj']; exact UInt8.lt_iff_toNat_lt.mp (of_decide_eq_true lt)
      have at' (i : Nat) : keyAt key (xs.swap (j + 1) j) i =
          if i = j then keyAt key xs (j + 1) else if i = j + 1 then keyAt key xs j
            else keyAt key xs i := by
        unfold keyAt
        rw [Array.getElem?_swap]
        by_cases e1 : i = j
        · subst e1; simp [h]
        · by_cases e2 : i = j + 1
          · subst e2; simp [Nat.lt_of_succ_lt h]
          · simp [e1, e2, Ne.symm e1, Ne.symm e2]
      obtain ⟨p, s⟩ := swapLoop_spec key m j (xs.swap (j + 1) j) (by simp; omega) (by omega)
        (fun a b ab bm bj => by
          have i1 := inv a j; have i2 := inv a b ab bm; have i3 := inv j b; have i4 := inv (j + 1) b
          rw [at', at']
          split <;> split <;> (try split) <;> first | omega | (simp_all; omega))
        (by simpa using hm)
      exact ⟨p.trans (Array.swap_perm ..), s⟩
    · rename_i ge
      have ge : keyAt key xs j ≤ keyAt key xs (j + 1) := by
        rw [kj, kj']
        exact Nat.le_of_not_lt fun l => ge (decide_eq_true (UInt8.lt_iff_toNat_lt.mpr l))
      refine ⟨.refl _, fun a b ab bm => ?_⟩
      by_cases e : b = j + 1
      · subst e
        by_cases e' : a = j
        · subst e'; exact ge
        · exact Nat.le_trans (inv a j (by omega) (by omega) (by omega)) ge
      · exact inv a b ab bm e

private theorem traverse_spec {α : Type} (key : α → UInt8) :
    ∀ (fuel i : Nat) (xs : Array α), xs.size ≤ i + fuel →
      (∀ a b, a < b → b < i → b < xs.size → keyAt key xs a ≤ keyAt key xs b) →
      let r := Array.insertionSort.traverse (fun a b => decide (key a < key b)) xs i fuel
      r.Perm xs ∧ ∀ a b, a < b → b < r.size → keyAt key r a ≤ keyAt key r b
  | 0, i, xs, hs, inv => by
    rw [Array.insertionSort.traverse]
    exact ⟨.refl _, fun a b ab hb => inv a b ab (by omega) hb⟩
  | fuel + 1, i, xs, hs, inv => by
    rw [Array.insertionSort.traverse]
    split
    · rename_i h
      obtain ⟨p, s⟩ := swapLoop_spec key i i xs h (Nat.le_refl _)
        (fun a b ab bi ne => inv a b ab (by omega) (by omega)) h
      obtain ⟨p', s'⟩ := traverse_spec key fuel (i + 1) _ (by rw [p.size_eq]; omega)
        (fun a b ab bi _ => s a b ab (by omega))
      exact ⟨p'.trans p, s'⟩
    · exact ⟨.refl _, fun a b ab hb => inv a b ab (by omega) hb⟩

/-- Insertion sort by key only changes the order. -/
public theorem sorted_perm {α : Type} (key : α → UInt8) (xs : Array α) :
    (xs.insertionSort fun a b => decide (key a < key b)).Perm xs :=
  (traverse_spec key xs.size 0 xs (by omega) (fun _ _ _ h => by omega)).1

/-- The keys after insertion sort are the counted keys. -/
public theorem sorted_keys {α : Type} (key : α → UInt8) (xs : Array α) :
    (xs.insertionSort fun a b => decide (key a < key b)).toList.map key = countedKeys key xs := by
  obtain ⟨p, s⟩ := traverse_spec key xs.size 0 xs (by omega) (fun _ _ _ h => by omega)
  change (xs.insertionSort fun a b => decide (key a < key b)).Perm xs at p
  have perm : ((xs.insertionSort fun a b => decide (key a < key b)).toList.map key).Perm
      (countedKeys key xs) := (p.toList.map key).trans (countedKeys_perm key xs).symm
  refine perm.eq_of_pairwise (fun a b _ _ h1 h2 => UInt8.le_antisymm h1 h2) ?_
    (countedKeys_sorted key xs)
  rw [List.pairwise_iff_getElem]
  intro a b ha hb ab
  simp only [List.length_map, Array.length_toList] at ha hb
  have := s a b ab hb
  change keyAt key (xs.insertionSort _) a ≤ keyAt key (xs.insertionSort _) b at this
  rw [keyAt_eq _ _ ha, keyAt_eq _ _ hb] at this
  simpa [UInt8.le_iff_toNat_le] using this

end JPEG2000.ByteKeySort
