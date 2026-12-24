import TreeThree.YoungBase
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Sort the rows, pad with zeroes and transpose. Comparing the
resulting sequences suffices for an injection between the original
row sets. Only the first three coordinates are needed for pricing
either orientation. -/
namespace TreeThree.Young
open Finset

noncomputable def perm (p : Part) : Equiv.Perm (Fin p.n) :=
  Tuple.sort (α:=OrderDual Nat) (fun i => (p.row i : OrderDual Nat))

noncomputable def row (p : Part) (i : Nat) :=
  if h : i < p.n then p.row (perm p ⟨i,h⟩) else 0

variable {p q : Part} {i j : Nat}

theorem rowPos : 0 < row p i ↔ i < p.n := by
  unfold row
  split
  · exact iff_of_true (p.pos _) (by assumption)
  omega

theorem rowDown (p : Part) : Antitone (row p) := by
  intro i j le
  unfold row
  split
  next h =>
    rw [dif_pos (le.trans_lt h)]
    have rev := Tuple.monotone_sort (α:=OrderDual Nat) (fun i => (p.row i : OrderDual Nat))
      (show (⟨i,le.trans_lt h⟩ : Fin p.n) ≤ ⟨j,h⟩ from le)
    exact rev
  exact Nat.zero_le _

theorem rowReflect (le : ∀ i, row p i ≤ row q i) : below p q := by
  have up (i : Fin p.n) : i.val < q.n :=
    rowPos.mp (Nat.lt_of_lt_of_le (rowPos.mpr i.isLt) (le i))
  let f : Fin p.n → Fin q.n := fun i => ⟨i.val,up i⟩
  have inj : Function.Injective f := fun _ _ h => Fin.ext (congrArg (Fin.val (n:=q.n)) h)
  refine ⟨perm q ∘ f ∘ (perm p).symm,(perm q).injective.comp
    (inj.comp (perm p).symm.injective),?_⟩
  intro i
  have h := le ((perm p).symm i).val
  rw [row,row,dif_pos (Fin.isLt _),dif_pos (up _)] at h
  simp only [Fin.eta,Equiv.apply_symm_apply] at h
  exact h

theorem rowsMass (p : Part) : ∑ i ∈ range p.n, row p i = mass p := by
  rw [Finset.sum_range,mass,←Fin.sum_univ_def]
  refine Eq.trans ?_ (Equiv.sum_comp (perm p) p.row)
  apply sum_congr rfl
  intro i _
  rw [row,dif_pos i.isLt]

theorem partialMass (p : Part) (n : Nat) : ∑ i ∈ range n, row p i ≤ mass p := by
  rw [← rowsMass]
  by_cases le : n ≤ p.n
  · exact sum_le_sum_of_subset (range_mono le)
  apply le_of_eq
  symm
  refine sum_subset (range_mono (by omega)) ?_
  intro i _ notin
  rw [row,dif_neg (fun h => notin (mem_range.mpr h))]

private theorem missing (p : Part) (j : Nat) : ∃ i, row p i ≤ j :=
  ⟨p.n,by rw [row,dif_neg (Nat.lt_irrefl _)]; omega⟩

noncomputable def col (p : Part) (j : Nat) := Nat.find (missing p j)

theorem transpose : i < col p j ↔ j < row p i := by
  refine ⟨fun h => Nat.lt_of_not_ge (Nat.find_min (missing p j) h),?_⟩
  intro h
  by_contra! le
  exact Nat.not_le_of_gt h ((rowDown p le).trans (Nat.find_spec (missing p j)))

theorem colDown (p : Part) : Antitone (col p) := by
  intro i j le
  by_contra! bad
  exact (Nat.lt_irrefl _) (transpose.mpr (le.trans_lt (transpose.mp bad)))

theorem colReflect (le : ∀ j, col p j ≤ col q j) : below p q := by
  apply rowReflect
  intro i
  by_contra! bad
  exact (Nat.lt_irrefl _) (transpose.mp ((transpose.mpr bad).trans_le (le _)))

private theorem rowIndicator (p : Part) (j : Nat) :
    ∑ i ∈ range p.n, (if j < row p i then 1 else 0 : Nat) = col p j := by
  have le : col p j ≤ p.n := Nat.find_min' (missing p j) (by
    rw [row,dif_neg (Nat.lt_irrefl _)]; omega)
  rw [←sum_subset (range_mono le) (by
    intro i _ h
    rw [if_neg (fun g => h (mem_range.mpr (transpose.mpr g)))])]
  have eq := sum_congr (s₁:=range (col p j)) (f:=fun i => if j < row p i then 1 else 0)
    rfl (fun i h => if_pos (transpose.mp (mem_range.mp h)))
  simpa using eq

theorem colMass (p : Part) : col p 0 + col p 1 + col p 2 ≤ mass p := by
  rw [←rowIndicator p 0,←rowIndicator p 1,←rowIndicator p 2,
    ←sum_add_distrib,←sum_add_distrib,←rowsMass]
  apply sum_le_sum
  intro i _
  repeat' first | split | omega

structure View where
  atIndex : Part → Nat → Nat
  down : ∀ p, Antitone (atIndex p)
  price : ∀ p, atIndex p 0 + atIndex p 1 + atIndex p 2 ≤ mass p
  lift : ∀ {p q}, (∀ i, atIndex p i ≤ atIndex q i) → below p q

instance : CoeFun View (fun _ => Part → Nat → Nat) := ⟨View.atIndex⟩

noncomputable def rows : View :=
  ⟨row,rowDown,fun p => by simpa [sum_range_succ] using partialMass p 3,rowReflect⟩

noncomputable def cols : View := ⟨col,colDown,colMass,colReflect⟩

theorem View.first (v : View) (p : Part) : v p 0 ≤ mass p := by
  have := v.price p
  omega

theorem View.two (v : View) (h : v p 2 = 0)
    (a : v p 0 ≤ v q 0) (b : v p 1 ≤ v q 1) : below p q := by
  apply v.lift
  rintro (_|_|i)
  · exact a
  · exact b
  exact (v.down p (show 2 ≤ i+2 by omega)).trans (h.le.trans (Nat.zero_le _))

theorem View.three (v : View) (h : v p 3 = 0) (a : v p 0 ≤ v q 0)
    (b : v p 1 ≤ v q 1) (c : v p 2 ≤ v q 2) : below p q := by
  apply v.lift
  rintro (_|_|_|i)
  · exact a
  · exact b
  · exact c
  exact (v.down p (show 3 ≤ i+3 by omega)).trans (h.le.trans (Nat.zero_le _))

#print axioms rows
#print axioms cols
end TreeThree.Young
