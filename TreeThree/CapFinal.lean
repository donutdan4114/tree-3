import TreeThree.HighExtra
import TreeThree.CapHeight

/-! The seven preliminary insertions permit a binary game at allowance
eight. This pays for a tower of endgame inversions. -/
namespace TreeThree.CapFinal
open MultiOrder (W)
open BinarySplit (v)
open CapWindow (Enough first middle)
open CapHeight (rounds ready)
open CapIter (cap ceiling diagonal)
open MarkerGrowth (iterate)
open FriedmanOrderBridge (TREE)
open Bracket (score)
open ExtraCap (refined)

theorem firstStage : Enough 16 := HighInsert.moreHigh (by have := ready; omega : 5 ≤ W 0)

theorem secondStage : Enough 65536 := by
  have h := HighInsert.tripleHigh ready
  rw [CapHeight.six] at h
  exact h

theorem gain : Enough rounds := by
  have h := HighInsert.extraHigh ready
  rw [CapHeight.eight] at h
  exact h

theorem large : 2 ≤ rounds := (by decide : 2 ≤ 65539).trans CapHeight.plenty

theorem phases :
    (W 0 ≤ first rounds ∧ first rounds ≤ Narrow.first) ∧
    (v 0 ≤ middle rounds ∧ middle rounds ≤ Narrow.middle ∧
      middle rounds + 4*rounds ≤ FourLabels.middle) ∧
    (TREEn.u 0 ≤ cap rounds ∧ cap rounds < refined) :=
  CapWindow.phases large gain

theorem upper : TREE 3 ≤ ceiling rounds ∧ ceiling rounds < score refined :=
  ⟨(CapWindow.interval large gain).2.2.1,CapWindow.reduced large gain⟩

theorem interval :
    diagonal (score BoostWindow.uLow) < score DiagonalNext.uLow ∧
    score DiagonalNext.uLow ≤ TREE 3 ∧ TREE 3 ≤ ceiling rounds ∧
    iterate diagonal rounds (ceiling rounds) < score refined ∧
    score refined < score FourLabels.top := CapWindow.interval large gain

#print axioms firstStage
#print axioms secondStage
#print axioms gain
#print axioms phases
#print axioms upper
#print axioms interval
end TreeThree.CapFinal
