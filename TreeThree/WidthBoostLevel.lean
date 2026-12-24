import TreeThree.PureLevels

/-! The depth comparison can be used with a new seed in each replay. -/
namespace TreeThree.WidthBoost
open MarkerGrowth (iterate)
open SafeGrowth (gain last)
open PureLevels (level)
open Hyper (op gainFast)
open BoostNext (forward gainSteps)

theorem spend {n k x d : Nat} (lo : 20 ≤ n) (small : k < x) :
    iterate (op n d gain) k n ≤ op n (d+1) gain x := by
  have c := Hyper.sound lo d gainFast
  exact (DiagonalNext.dominant c lo k).trans
    (DiagonalNext.highLevel c lo small)

theorem reach (n d : Nat) (lo : 20 ≤ n) {x y : Nat} (big : 20 ≤ y) (le : x ≤ y) :
    y + level d x + 10 ≤ iterate (op n d gain) 3 y := by
  induction d generalizing x y with
  | zero =>
    have h := PureGrowth.growthAt big le
    have a := (forward gainFast.1 big (by decide : 2 ≤ 18)).trans
      (Hyper.advances lo 0 gainFast big)
    have more := forward (Hyper.fast lo 0 gainFast).1 big (by decide : 1 ≤ 3)
    exact h.trans (a.trans more)
  | succ d ih =>
    let f := op n d gain
    let g := op n (d+1) gain
    have r (i : Nat) : y + iterate (level d) i x + 10 ≤ iterate f (y+3*i) n := by
      induction i with
      | zero =>
        have h := gainSteps (Hyper.fast lo d gainFast).1 lo y
        simp only [iterate,Nat.mul_zero,Nat.add_zero]
        unfold f
        omega
      | succ i step =>
        rw [last,Nat.mul_succ,←Nat.add_assoc,SafeGrowth.plus]
        have a := ih (x:=iterate (level d) i x) (y:=iterate f (y+3*i) n)
          (by omega) (by omega)
        exact Nat.le_trans (by omega) a
    have s := (Hyper.fast lo (d+1) gainFast).1
    have a : 3*y+1 ≤ g y := s y big
    have b : 3*g y+1 ≤ g (g y) := s _ (by omega)
    have c := spend (n:=n) (d:=d) (k:=y+3*x) (x:=g (g y)) lo (by omega)
    exact (r x).trans c

#print axioms reach
end TreeThree.WidthBoost
