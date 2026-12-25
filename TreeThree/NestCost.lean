import TreeThree.VectorWidth

/-! Reserve room for nested vectors. Each level allows up to z
coordinates with at most z copies of a letter costing at most 4z. -/
namespace TreeThree.NestCost
open TreeResearch
open GoucherRuns (weak)
open VectorTag (mass)

variable {i k z u d t r : Nat} {A V : Tree 1} {xs : List (Tree 1)}

def room (k z i : Nat) := 6*k+1+4*(z-i)*z^3
def space (k z i d : Nat) := room k z (i+1) + 4*(z-d)*z^2

theorem openSpace (k z i : Nat) : room k z (i+1) ≤ space k z i z :=
  Nat.le_add_right _ _

theorem closeSpace (k : Nat) (lt : i < z) : space k z i 0 ≤ room k z i := by
  unfold space room
  rw [Nat.sub_zero,show z-i = z-(i+1)+1 by omega]
  exact le_of_eq (by ring)

private theorem quartic (hz : 32 ≤ z) : 4*z*z^3+3*z ≤ weak z := by
  apply le_trans _ (Spine.weakExp z (by omega))
  induction z,hz using Nat.le_induction with
  | base => decide
  | succ z h ih =>
    rw [Nat.pow_succ 2 z]
    nlinarith [Nat.mul_le_mul_right z h, Nat.mul_le_mul_right (z^2) h,
      Nat.mul_le_mul_right (z^3) h]

theorem charge (hz : 32 ≤ z) (budget : mass xs ≤ room k z 0)
    (fit : 3*A.n + 6*k + 11 + weak z ≤ t) :
    3*A.n + mass xs + 3*z + 10 ≤ t := by
  rw [room,Nat.sub_zero] at budget
  have := quartic hz
  omega

private theorem mono (k i d : Nat) (inc : z ≤ u) : space k z i d ≤ space k u i d := by
  unfold space room
  have part (a n : Nat) : 4*(z-a)*z^n ≤ 4*(u-a)*u^n :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right inc a))
      (Nat.pow_le_pow_left inc _)
  exact Nat.add_le_add (Nat.add_le_add_left (part _ _) _) (part _ _)

theorem update (hz : 32 ≤ z) (lt : i < z) (hd : d+1 ≤ z)
    (cap : V.n ≤ 2*i+d+4) (budget : mass xs ≤ space k z i (d+1))
    (hr : r < z) (inc : z ≤ u) :
    mass (xs ++ List.replicate r V) ≤ space k u i d := by
  rw [VectorTag.mass_append,VectorTag.mass_replicate]
  have add := Nat.mul_le_mul hr.le (show V.n ≤ 4*z by omega)
  apply le_trans _ (mono _ _ _ inc)
  apply le_trans (Nat.add_le_add budget add)
  unfold space
  rw [show z-d = z-(d+1)+1 by omega]
  exact le_of_eq (by ring)

#print axioms openSpace
#print axioms closeSpace
#print axioms charge
#print axioms update
end TreeThree.NestCost
