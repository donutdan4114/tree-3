import TreeThree.CapIter

/-! Reuse any verified gain of at least eight turns at the first
one-colour phase. Every complete group of four enables one inversion. -/
namespace TreeThree.CapWindow
open MultiOrder (W)
open BinarySplit (v low)
open ClockMath (binary ternary back binaryInv ternaryInv)
open CapIter (cap advance ceiling diagonal)
open MarkerGrowth (iterate)
open FriedmanOrderBridge (TREE)
open Bracket (score)
open ExtraCap (refined)

def Enough (k : Nat) := v 0 + 4*k ≤ Ternary.finish (W 0+1)

def middle (k : Nat) := min (FourLabels.middle - 4*k) (min Narrow.middle (back binary (cap k)))
def first (k : Nat) := min Narrow.first (back ternary (middle k))

theorem reserve {k} (g : Enough k) :
    v 0 + 4*k ≤ FourLabels.middle ∧ iterate advance k (TREEn.u 0) ≤ FourLabels.top := by
  have room : 7 ≤ FourLabels.limit := by
    have := Bracket.enough.trans (BandTail.lower.trans FourLabels.upper)
    omega
  have limit := (Bracket.inverse room _).mp Narrow.shiftedLimit
  exact ⟨g.trans ((binaryInv _ _).mp ((PhaseBounds.smallPhase _).trans limit)),
    (CapIter.paid k).trans ((Nat.add_le_add g (FundingTail.peakMono low g)).trans limit)⟩

theorem phases {k} (size : 2 ≤ k) (g : Enough k) :
    (W 0 ≤ first k ∧ first k ≤ Narrow.first) ∧
    (v 0 ≤ middle k ∧ middle k ≤ Narrow.middle ∧ middle k + 4*k ≤ FourLabels.middle) ∧
    (TREEn.u 0 ≤ cap k ∧ cap k < refined) := by
  obtain ⟨mv,h⟩ := reserve g
  obtain ⟨a,b,_⟩ := CapIter.compare size h
  have prior := Narrow.ceilings
  have right := (PhaseBounds.backward a).1
  have m : v 0 ≤ middle k := Nat.le_min.mpr ⟨by omega,Nat.le_min.mpr ⟨prior.2.1.1,right⟩⟩
  have l : W 0 ≤ back ternary (middle k) :=
    (ternaryInv _ _).mp ((PhaseBounds.forward 0).1.trans m)
  refine ⟨⟨Nat.le_min.mpr ⟨prior.1.1,l⟩,Nat.min_le_left _ _⟩,
    ⟨m,(Nat.min_le_right _ _).trans (Nat.min_le_left _ _),?_⟩,a,b⟩
  unfold middle
  omega

theorem interval {k} (size : 2 ≤ k) (g : Enough k) :
    diagonal (score BoostWindow.uLow) < score DiagonalNext.uLow ∧
    score DiagonalNext.uLow ≤ TREE 3 ∧ TREE 3 ≤ ceiling k ∧
    iterate diagonal k (ceiling k) < score refined ∧ score refined < score FourLabels.top := by
  obtain ⟨_,_,u,v⟩ := CapIter.compare size (reserve g).2
  have le := Narrow.windows.2.2
  exact ⟨ScoreGrowth.lower,Narrow.bounds.2.1,u,v,Bracket.strict
    (by have := CapIter.start; have := le.2.2.1; omega) le.2.2.2⟩

theorem reduced {k} (size : 2 ≤ k) (g : Enough k) :
    ceiling k < score refined := by
  have all (m x : Nat) : x ≤ iterate diagonal m x := by
    induction m with
    | zero => exact le_rfl
    | succ m ih => rw [SafeGrowth.last]; exact ih.trans (CapIter.diagonalUp _)
  exact (all k _).trans_lt (interval size g).2.2.2.1

#print axioms reserve
#print axioms phases
#print axioms interval
#print axioms reduced
end TreeThree.CapWindow
