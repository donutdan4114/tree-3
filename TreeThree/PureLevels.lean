import TreeThree.PureGrowth

/-! A uniform comparison with all finite levels above the fourth
tower diagonal. Three applications at depth d suffice for level d+4.
The seed of the numerical operation remains fixed during the induction. -/
namespace TreeThree.PureLevels
open MarkerGrowth (iterate)
open SafeGrowth (gain last)
open SafeBound (base)
open Hyper (op gainFast)
open BoostNext (forward gainSteps)

def R : Nat → Nat → Nat
  | 0 => CombReplay.tower
  | d+1 => fun x => iterate (R d) x x

private theorem up {g : Nat → Nat} (h : ∀ x, x ≤ g x) (x k : Nat) :
    x ≤ iterate g k x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [last]; exact ih.trans (h _)

theorem grows (d x : Nat) : x ≤ R d x := by
  induction d generalizing x with
  | zero => exact (show x ≤ x+2 by omega).trans (TowerResidues.grow x)
  | succ d ih => exact up ih x x

theorem mono {a b : Nat} (le : a ≤ b) {x : Nat} (pos : 0 < x) : R a x ≤ R b x := by
  induction b,le using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    cases x with
    | zero => contradiction
    | succ x => exact ih.trans (up (grows b) (R b (x+1)) x)

def level : Nat → Nat → Nat
  | 0 => HyperFinal.fourth
  | d+1 => fun x => iterate (level d) x x

theorem identify (d : Nat) : R (4+d) = level d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    funext x
    rw [←Nat.add_assoc,R,ih,level]

theorem reach (d : Nat) {x y : Nat} (big : 20 ≤ y) (le : x ≤ y) :
    y + level d x + 10 ≤ iterate (op base d gain) 3 y := by
  induction d generalizing x y with
  | zero =>
    have h := PureGrowth.growthAt big le
    have a := (forward gainFast.1 big (by decide : 2 ≤ 18)).trans
      (Hyper.advances SafeBound.large 0 gainFast big)
    have more := forward (Hyper.fast SafeBound.large 0 gainFast).1 big (by decide : 1 ≤ 3)
    exact h.trans (a.trans more)
  | succ d ih =>
    let f := op base d gain
    let g := op base (d+1) gain
    have r (i : Nat) : y + iterate (level d) i x + 10 ≤ iterate f (y+3*i) base := by
      induction i with
      | zero =>
        have h := gainSteps (Hyper.fast SafeBound.large d gainFast).1 SafeBound.large y
        simp only [iterate,Nat.mul_zero,Nat.add_zero]
        unfold f
        omega
      | succ i step =>
        rw [last,Nat.mul_succ,←Nat.add_assoc,SafeGrowth.plus]
        have a := ih (x:=iterate (level d) i x) (y:=iterate f (y+3*i) base)
          (by omega) (by omega)
        exact Nat.le_trans (by omega) a
    have s := (Hyper.fast SafeBound.large (d+1) gainFast).1
    have a : 3*y+1 ≤ g y := s y big
    have b : 3*g y+1 ≤ g (g y) := s _ (by omega)
    have c := HyperCompare.spend (d:=d) (k:=y+3*x) (x:=g (g y)) (by omega)
    exact (r x).trans c

#print axioms reach
end TreeThree.PureLevels
