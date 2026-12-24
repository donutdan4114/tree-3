import TreeThree.HyperFinal

/-! Compare the preceding tower diagonals with iterations of the
one-colour maximum. Two gain steps suffice for the fourth diagonal
even after paying for the input and ten additional vertices. -/
namespace TreeThree.PureGrowth
open MarkerGrowth (iterate)
open HyperFinal (grow fourth)
open GoucherRuns (weak weakGrow iterGrow)
open SafeGrowth (gain gainWeak iterSteps iterMono plus last)

variable {x y : Nat}

private theorem ample (big : 20 ≤ x) : 6*x ≤ weak x := by
  apply Nat.le_trans _ (Spine.weakExp _ (by omega))
  induction x,big using Nat.le_induction with
  | base => decide
  | succ x h ih => rw [Nat.pow_succ]; omega

private theorem weakMono {a b : Nat} (le : a ≤ b) : weak a ≤ weak b :=
  FundingTail.peakMono _ (Nat.add_le_add_right le _)

theorem growWeak (big : 20 ≤ x) : x + grow x ≤ weak (weak x) := by
  have h := weakGrow x
  have a := ample (show 20 ≤ weak x by omega)
  unfold grow
  omega

theorem repeatGrow (big : 20 ≤ x) (k : Nat) :
    iterate grow k x ≤ iterate weak (2*k) x := by
  induction k with
  | zero => rw [Nat.mul_zero,iterate,iterate]
  | succ k ih =>
    rw [last,Nat.mul_succ,plus]
    have := iterGrow grow HyperFinal.rise k x
    exact (Nat.le_add_left _ _).trans
      ((growWeak (x:=iterate grow k x) (by omega)).trans (weakMono (weakMono ih)))

/-- A larger seed may pay for a smaller argument, with its entire
original value still left over. -/
theorem growthAt (big : 20 ≤ y) (le : x ≤ y) :
    y + fourth x + 10 ≤ gain (gain y) := by
  have lo : 10 ≤ y := by omega
  let z := iterate grow (2*x) y
  have fit : y ≤ z := (Nat.le_add_right _ _).trans (iterGrow grow HyperFinal.rise (2*x) y)
  have b : fourth x ≤ z + weak z :=
    (HyperFinal.repeatThird lo (le.trans (HyperCycles.start lo)) x).trans
      (HyperCycles.cap (lo.trans fit))
  have g : y + fourth x + 10 ≤ weak (weak z) := by
    have h := growWeak (big.trans fit)
    unfold grow at h
    omega
  have more : z ≤ iterate weak (y+2*(2*x)) 1 := by
    rw [plus]
    have start : y ≤ iterate weak y 1 := by have := iterGrow weak weakGrow y 1; omega
    exact (repeatGrow big (2*x)).trans (iterMono weakMono _ start)
  have steps : y+2*(2*x)+2 ≤ gain y := by
    have enough := (ample big).trans (gainWeak y (by omega))
    omega
  have result := iterSteps (x:=1) weakGrow steps
  rw [plus] at result
  exact g.trans ((weakMono (weakMono more)).trans result)

theorem growth2 (big : 20 ≤ x) :
    x + fourth x + 10 ≤ gain (gain x) :=
  growthAt big (Nat.le_refl _)

#print axioms growth2
end TreeThree.PureGrowth
