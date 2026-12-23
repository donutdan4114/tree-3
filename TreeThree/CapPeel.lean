import TreeThree.Narrow

/-! Each four extra turns at the binary noncomb phase pay for a
complete comb ending. The extra turn at the previous phase pays for
two such endings in succession. -/
namespace TreeThree.CapPeel
open MultiOrder (W)
open BinarySplit (v low)
open Bracket (score)
open LowFork (finish)

theorem step {s : Nat} (fit : 6 ≤ finish s) : score (finish s) + 5 ≤ finish (s+4) := by
  have h := LowFork.step s
  rw [←ExtraCap.scoreClose fit] at h
  omega

theorem twice {s : Nat} (fit : 6 ≤ finish s) :
    score (score (finish s)+5)+5 ≤ finish (s+8) := by
  have a := step fit
  have b : 6 ≤ finish (s+4) := fit.trans ((Bracket.grows _).trans
    ((Nat.le_add_right _ 5).trans a))
  exact (Nat.add_le_add_right (Bracket.mono a) 5).trans (step b)

private theorem big : 13 ≤ W 0 := by
  have := MultiOrder.large 0
  have := DecimalReduction.magnitude
  omega

theorem shifted : finish (v 0+8) ≤ FourLabels.top := by
  have gain : v 0+8 ≤ Ternary.finish (W 0+1) :=
    ExtraCap.Gain.moreHigh (by have := big; omega : 4 ≤ W 0)
  have room : 7 ≤ FourLabels.limit := by
    have := Bracket.enough.trans (BandTail.lower.trans FourLabels.upper)
    omega
  exact (Nat.add_le_add gain (FundingTail.peakMono low gain)).trans
    ((Bracket.inverse room _).mp Narrow.shiftedLimit)

theorem raw : score (score (TREEn.u 0)+5)+5 ≤ FourLabels.top := by
  have h : 6 ≤ finish (v 0) := by rw [LowFork.atV]; have := Optimum.large 0; omega
  have bound := (twice h).trans shifted
  rwa [LowFork.atV] at bound

theorem credit_le : ExtraCap.credit ≤ TREEn.u 0 := by
  have room : 13 ≤ v 0 := big.trans (Nat.le_add_right _ _)
  have h := ExtraCap.Gain.moreLow (by omega : 5 ≤ v 0-8) 7 1
  rw [show v 0-8+7+1 = v 0 by omega,LowFork.atV] at h
  exact (Nat.le_add_left _ _).trans h

#print axioms step
#print axioms twice
#print axioms shifted
#print axioms raw
#print axioms credit_le
end TreeThree.CapPeel
