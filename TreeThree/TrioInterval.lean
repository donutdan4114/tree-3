import TreeThree.TrioBudget
import TreeThree.SelfPaidBound

/-! Successive improvements to the guaranteed length and a stricter
ceiling, including a comparison requiring only arithmetic endpoints. -/
namespace TreeThree.Trio
open FriedmanOrderBridge (TREE)
open MarkerGrowth (iterate)
open WidthBoost (jump)
open Repeated (climb newLow newHigh)
open SelfPaid (high bonus)
open UpperIter (raise)
open GoucherRuns (weak)

noncomputable def lower := iterate jump extra NestedRun.lower
def fixedLow := iterate climb rounds NestedRun.fixedLow

theorem room : 21 + PureFinal.width + 4*(NestedRun.steps+extra) ≤ 10+wide := by
  have pay := Spine.four extra (by have := roundsBig.trans roundFits; omega)
  have slots : 4*PureFinal.width ≤ NestedRun.length :=
    TwinRun.lengthLarge.trans (NestedRun.previous.trans
      (NestedRun.raise (by have := NestedRun.ample; omega : 2 ≤ NestedRun.count)))
  have := thickLower
  have := singleLower
  unfold NestedRun.steps wide duration
  omega

theorem lowerBound : lower ≤ TREE 3 := by
  unfold lower NestedRun.lower
  rw [←SafeGrowth.plus,show NestedRun.steps+1+extra=NestedRun.steps+extra+1 by omega]
  exact TwinRun.finish UpperGhost.order (optimalPlay UpperGhost.order) room

theorem improves {x r : Nat} (p : 0 < x) (h : x ≤ NestedRun.lower)
    (a : 0 < r) (b : r ≤ extra) : iterate climb r x < lower := by
  have big : 30 ≤ NestedRun.lower := Repeated.bottom.trans (Repeated.jumps Repeated.bottom (NestedRun.steps+1))
  have m := Repeated.follow p big h (show r-1 ≤ extra-1 by omega)
  rwa [Nat.sub_add_cancel a,Nat.sub_add_cancel (show 1 ≤ extra by omega)] at m

theorem merge (i j k x : Nat) :
    iterate climb (i+j+k) x = iterate climb k (iterate climb j (iterate climb i x)) := by
  rw [SafeGrowth.plus,SafeGrowth.plus]

theorem roundPos : 0 < rounds := Nat.lt_of_lt_of_le (by decide : 0 < 20) roundsBig

theorem across : iterate climb (TwinRun.turns + NestedRun.turns + rounds) newLow < lower := by
  have a := TwinRun.symbolic
  have p : 0 < newLow := Nat.lt_of_lt_of_le (by decide : 0 < 30) TwinRun.oldLarge
  have q := Nat.lt_of_lt_of_le p (Repeated.grew newLow TwinRun.turns)
  have b := NestedRun.improves NestedRun.turnsPositive NestedRun.arithmeticGap q a.le
  have u := Nat.lt_of_lt_of_le q (Repeated.grew (iterate climb TwinRun.turns newLow) NestedRun.turns)
  exact lt_of_eq_of_lt (merge TwinRun.turns NestedRun.turns rounds newLow)
    (improves u b.le roundPos roundFits)

theorem strict : newLow < lower := (Repeated.grew newLow (TwinRun.turns + NestedRun.turns + rounds)).trans_lt across

theorem fixed : fixedLow < lower :=
  improves (x:=NestedRun.fixedLow) (r:=rounds) ((Nat.zero_le TwinRun.fixedLow).trans_lt NestedRun.arithmetic.1)
    NestedRun.arithmetic.2.1.le roundPos roundFits

theorem comparison :
    iterate climb (TwinRun.turns + NestedRun.turns + rounds) newLow < lower ∧ lower ≤ TREE 3 ∧ TREE 3 ≤ high ∧
    iterate raise (bonus high) high + 6*high ≤ newHigh ∧ high < newHigh :=
  ⟨across,lowerBound,SelfPaid.upper,SelfPaid.gap,SelfPaid.strict⟩

theorem arithmetic :
    Repeated.fixedLow < fixedLow ∧ fixedLow < lower ∧ lower ≤ TREE 3 ∧
    TREE 3 ≤ high ∧ high ≤ SelfPaid.arithmeticHigh ∧
    SelfPaid.arithmeticHigh < Repeated.fixedHigh := by
  have g := TwinRun.fixedStrict.trans NestedRun.arithmetic.1
  exact ⟨g.trans_le (Repeated.grew NestedRun.fixedLow rounds),fixed,lowerBound,SelfPaid.upper,
    SelfPaid.arithmetic.2.1,SelfPaid.arithmetic.2.2.2⟩

theorem iterateFixed : iterate climb rounds (iterate climb NestedRun.turns (iterate climb TwinRun.turns Repeated.fixedLow)) = iterate climb (TwinRun.turns + NestedRun.turns + rounds) Repeated.fixedLow :=
  (merge TwinRun.turns NestedRun.turns rounds Repeated.fixedLow).symm

#print axioms comparison
#print axioms arithmetic
#print axioms iterateFixed

end TreeThree.Trio
