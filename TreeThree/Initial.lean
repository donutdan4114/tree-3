import TreeThree.Bars

/-!
The last possible positions for a new factor are counted by one plus the
number of consecutive bars starting at zero. In the reversed encoding,
discarding the first coordinate removes the largest bar. This changes
both counts by one exactly when every remaining exponent is zero.
-/

namespace GeneralLex.Bars
open MonomialShadow Finset
attribute [-instance] instDecidableEqFin
variable {k : ℕ}

private noncomputable def initialsNat (s : Finset ℕ) : Finset ℕ :=
  s.filter (fun i => range i ⊆ s)

private theorem attach_initials {n : ℕ} (s : Finset ℕ) (h : ∀ i ∈ s, i < n) :
    (FourShadow.initials (s.attachFin h)).card = (initialsNat s).card := by
  have small : ∀ i ∈ initialsNat s, i < n := fun i hi => h i (mem_filter.mp hi).1
  suffices FourShadow.initials (s.attachFin h) = (initialsNat s).attachFin small by
    rw [this, card_attachFin]
  ext i
  rw [FourShadow.mem_initials, mem_attachFin, mem_attachFin, initialsNat, mem_filter]
  apply and_congr_right
  intro _
  constructor
  · intro ok j hj
    have lt := mem_range.mp hj
    exact (mem_attachFin h (a := ⟨j, lt.trans i.isLt⟩)).mp (ok _ lt)
  · intro ok j lt
    exact (mem_attachFin h).mpr (ok (mem_range.mpr lt))

private theorem range_insert {n i : ℕ} {s : Finset ℕ} (le : i ≤ n) :
    range i ⊆ insert n s ↔ range i ⊆ s := by
  refine ⟨fun h j hj => ?_, fun h j hj => mem_insert_of_mem (h hj)⟩
  exact (mem_insert.mp (h hj)).resolve_left ((mem_range.mp hj).trans_le le).ne

private theorem full_range (x : Exps (k+1)) :
    range (k + degree x) ⊆ bars x ↔ degree x = 0 := by
  constructor
  · intro sub
    have le := card_le_card sub
    rw [card_range, card] at le
    omega
  · intro zero
    have sub : bars x ⊆ range (k + degree x) :=
      fun i hi => mem_range.mpr (bound _ i hi)
    rw [eq_of_subset_of_card_le sub (by rw [card_range, card, zero]; omega)]

private theorem count_bars (x : Exps (k+1+1)) :
    (initialsNat (bars x)).card =
      (if degree (rest x) = 0 then 1 else 0) + (initialsNat (bars (rest x))).card := by
  classical
  rw [bars, initialsNat, initialsNat, card_filter, sum_insert (fresh _), card_filter]
  simp only [range_insert le_rfl, full_range]
  congr 1
  apply sum_congr rfl
  intro i hi
  simp only [range_insert (bound _ _ hi).le]

private theorem count_ends (x : Exps (k+1)) :
    (ends x).card = (if degree (rest x) = 0 then 1 else 0) + (ends (rest x)).card := by
  classical
  have head : (∀ j : Fin (k+1), 0 < j → x j = 0) ↔ degree (rest x) = 0 := by
    rw [Fin.forall_fin_succ, deg_zero]
    simp [Fin.succ_pos, rest]
  rw [ends, ends, card_filter, all, sum_insert (zero_missing _), sum_map,
    card_filter]
  simp only [head]
  congr 1
  apply sum_congr rfl
  intro i _
  have eq : (∀ j, Fin.succEmb k i < j → x j = 0) ↔ (∀ j, i < j → rest x j = 0) := by
    rw [Fin.forall_fin_succ]
    simp [rest]
  simp only [eq]

private theorem count_nat (x : Exps (k+1)) :
    (ends x).card = 1 + (initialsNat (bars x)).card := by
  induction k with
  | zero =>
    have one : ends x = univ := by
      ext i
      rw [mem_ends]
      exact iff_of_true (fun j lt => False.elim (by omega)) (mem_univ _)
    rw [one]; simp [bars, initialsNat]
  | succ k ih =>
    rw [count_ends, count_bars, ih]
    omega

theorem encoding_count {k d : ℕ} (x : Exps (k+1)) (h : degree x = d) :
    (ends x).card = 1 + (FourShadow.initials
      ((bars x).attachFin (n:=k+d) (by rw [← h]; exact bound x))).card := by
  rw [attach_initials]
  exact count_nat x

#print axioms encoding_count
end GeneralLex.Bars
