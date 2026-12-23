import TreeThree.ExtraCapGain
import TreeThree.ScoreGrowth

/-! Strictly narrower intervals for all three remaining phase clocks.
The extra turn in the terminal grammars works before the first pure
phase. Its effect survives each inverse clock even if inversion of
the final score estimate alone would lose it. -/
namespace TreeThree.Narrow
open MultiOrder (W)
open BinarySplit (v)
open ClockMath (back ternary binary binaryInv ternaryInv)
open Bracket (score)
open ExtraCap (credit refined)
open MarkerGrowth (iterate)
open CombReplay (tower)
open FriedmanOrderBridge (TREE)

/-- The full two-phase endpoint with the extra turn fits under the old limit. -/
theorem shiftedLimit :
    score (LowFork.finish (Ternary.finish (W 0+1))) ≤ FourLabels.limit := by
  have big : 6 ≤ LowFork.finish (Ternary.finish (W 0+1)) := by
    have := ExtraCap.shifted
    have := ExtraCap.ample
    omega
  have room : score (LowFork.finish (Ternary.finish (W 0+1))) + 1 ≤
      W 0+1 + GlobalExchange.peak (W 0+1) (fun _ : TreeResearch.Tree 1 => True) := by
    rw [ExtraCap.scoreClose big]
    exact Ternary.onward _
  have a := room.trans (ExtraCap.pureRoom ExtraCap.three)
  have b := room.trans (ExtraCap.pureRoom ExtraCap.fork)
  have c := room.trans (ExtraCap.pureRoom ExtraCap.payload)
  have d := room.trans (ExtraCap.pureRoom ExtraCap.four)
  unfold FourLabels.limit PayloadBound.limit SingleCeiling.limit
  omega

theorem margin :
    W 0+1 ≤ FourLabels.first ∧ v 0+8 ≤ FourLabels.middle ∧
    TREEn.u 0+credit ≤ FourLabels.top := by
  have large : 7 ≤ FourLabels.limit := by
    have := Bracket.enough.trans (BandTail.lower.trans FourLabels.upper)
    omega
  have t : LowFork.finish (Ternary.finish (W 0+1)) ≤ FourLabels.top :=
    (Bracket.inverse large _).mp shiftedLimit
  have m : Ternary.finish (W 0+1) ≤ FourLabels.middle :=
    (binaryInv _ _).mp ((PhaseBounds.smallPhase _).trans t)
  have fit : 8 ≤ W 0 := (PhaseBounds.early.trans (Nat.le_succ _)).trans PhaseBounds.floorW
  have gain : v 0+8 ≤ Ternary.finish (W 0+1) :=
    ExtraCap.Gain.moreHigh (by omega : 4 ≤ W 0)
  exact ⟨(ternaryInv _ _).mp ((PhaseBounds.largePhase _).trans m),gain.trans m,
    ExtraCap.shifted.trans t⟩

def middle := min (FourLabels.middle - 8) (back binary refined)
def first := min (FourLabels.first - 1) (back ternary middle)

private theorem trim {a b k t : Nat} (gap : a+k ≤ b) (h : a ≤ t) :
    a ≤ min (b-k) t ∧ min (b-k) t + k ≤ b := by omega

private theorem exactSub {a b k t : Nat} (gap : a+k ≤ b) (h : t = b-k) :
    t+k = b := by omega

/-- Keep both the direct margin and the propagated margin at each clock. -/
theorem ceilings :
    (W 0 ≤ first ∧ first+1 ≤ FourLabels.first) ∧
    (v 0 ≤ middle ∧ middle+8 ≤ FourLabels.middle) ∧
    (TREEn.u 0 ≤ refined ∧ refined+credit = FourLabels.top) := by
  obtain ⟨w,g,k⟩ := margin
  have u := ExtraCap.refinedBounds.1
  have b : v 0 ≤ middle ∧ middle+8 ≤ FourLabels.middle :=
    trim g (PhaseBounds.backward u).1
  have a : W 0 ≤ first ∧ first+1 ≤ FourLabels.first :=
    trim w ((ternaryInv _ _).mp ((PhaseBounds.forward 0).1.trans b.1))
  exact ⟨a,b,u,exactSub k (t:=refined) rfl⟩

theorem windows :
    (BoostWindow.wLow < DiagonalNext.wLow ∧ DiagonalNext.wLow ≤ W 0 ∧
      W 0 ≤ first ∧ first < FourLabels.first) ∧
    (BoostWindow.vLow < DiagonalNext.vLow ∧ DiagonalNext.vLow ≤ v 0 ∧
      v 0 ≤ middle ∧ middle < FourLabels.middle) ∧
    (BoostWindow.uLow < DiagonalNext.uLow ∧ DiagonalNext.uLow ≤ TREEn.u 0 ∧
      TREEn.u 0 ≤ refined ∧ refined < FourLabels.top) := by
  obtain ⟨⟨w,s⟩,⟨v,t⟩,u,r⟩ := ceilings
  have := ExtraCap.ample
  have := DiagonalNext.gainW
  have := DiagonalNext.gainV
  exact ⟨⟨by omega,DiagonalNext.floorW,w,s⟩,⟨by omega,DiagonalNext.floorV,v,by omega⟩,
    DiagonalNext.strictU,DiagonalNext.floorU,u,by omega⟩

theorem upperJump {n : Nat} (less : n < 2*credit) :
    iterate tower n (score refined) < score FourLabels.top := by
  have lo := ScoreGrowth.start.trans (BoostWindow.floorU.trans ceilings.2.2.1)
  have := ceilings.2.2.2
  exact ScoreGrowth.many lo (by omega)

theorem bounds :
    iterate tower (score BoostWindow.uLow) (score BoostWindow.uLow) < score DiagonalNext.uLow ∧
    score DiagonalNext.uLow ≤ TREE 3 ∧ TREE 3 ≤ score refined ∧
    iterate tower credit (score refined) < score FourLabels.top :=
  ⟨ScoreGrowth.lower,DiagonalNext.bounds.2.2.2.1,ExtraCap.refinedBounds.2.2.1,
    upperJump (by have := ExtraCap.ample; omega)⟩

#print axioms shiftedLimit
#print axioms margin
#print axioms ceilings
#print axioms windows
#print axioms upperJump
#print axioms bounds
end TreeThree.Narrow
