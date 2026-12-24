import RapidSeed
import VectorClock
import TreeThree.ShiftTax

/-! Round the two new upper estimates together. Each branch must
pay for the score iteration before the old minimum is taken. -/
noncomputable section
namespace TreeBounds.ShiftClock
open TreeThree
open TreeThree.Bracket (score last)
open Refined (lift)

private theorem equalIter (f : ℕ → ℕ) (i x : ℕ) :
    f^[i] x = MarkerGrowth.iterate f i x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => exact ih _

theorem combine {r : ℕ} (safe : FriedmanOrderBridge.TREE 3 ≤ r) (cheap : lift r ≤ TrimSeed.ceiling) :
    let H := score (last (min ShiftTax.high r))
    FriedmanOrderBridge.TREE 3 ≤ H ∧ H < lift H ∧ lift H ≤ Fresh.high := by
  let C := min ShiftTax.high r
  let H := score (last C)
  have big : 1000 ≤ FriedmanOrderBridge.TREE 3 := DoubleTax.large
  have fits : FriedmanOrderBridge.TREE 3 ≤ C := le_min ShiftTax.upper safe
  have lo : 7 ≤ C := by omega
  have lower : FriedmanOrderBridge.TREE 3 ≤ H := by
    rw [Bracket.formula] at fits ⊢
    exact Bracket.mono ((Bracket.inverse lo _).mp fits)
  have cap : H ≤ C := (Bracket.inverse lo _).mpr le_rfl
  have pay : lift ShiftTax.high ≤ TaxLeap.Diagonal.high := by
    unfold lift
    rw [equalIter]
    exact ShiftTax.paid
  have le : lift H ≤ Fresh.ceiling :=
    le_min ((Refined.monotone (cap.trans (min_le_left _ _))).trans pay)
      ((Refined.monotone (cap.trans (min_le_right _ _))).trans cheap)
  have old : 7 ≤ Fresh.ceiling := (show 7 ≤ 1000 by decide).trans (big.trans
    (Fresh.bounds.1.trans Fresh.bounds.2))
  suffices aux : ∀ {i : ℕ}, 0 < i → lift i ≤ Fresh.ceiling → lift i ≤ Fresh.high from
    ⟨lower,Refined.grow (by change 6 ≤ H; omega),aux (i:=H) (by omega) le⟩
  intro i p h
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  unfold lift at *
  rw [Function.iterate_succ_apply'] at h ⊢
  exact Bracket.mono ((Bracket.inverse old _).mp h)

def ceiling := min ShiftTax.high RapidSeed.ceiling
def high := score (last ceiling)

theorem gap :
    FriedmanOrderBridge.TREE 3 ≤ high ∧ high < lift high ∧ lift high ≤ Fresh.high :=
  combine RapidSeed.tight RapidSeed.reduction

theorem interval :
    VectorClock.low ≤ FriedmanOrderBridge.TREE 3 ∧
    FriedmanOrderBridge.TREE 3 ≤ high ∧ high < Fresh.high :=
  ⟨VectorClock.lower.2,gap.1,gap.2.1.trans_le gap.2.2⟩

theorem separation :
    score^[VectorWidth.bank] GraftClock.low < VectorClock.low ∧
    VectorClock.low ≤ FriedmanOrderBridge.TREE 3 ∧
    FriedmanOrderBridge.TREE 3 ≤ high ∧ score^[high] high ≤ Fresh.high :=
  ⟨VectorClock.lowerGap,interval.1,gap.1,gap.2.2⟩

#check interval
#check separation
#print axioms combine
#print axioms gap
#print axioms interval
#print axioms separation
end TreeBounds.ShiftClock
end
