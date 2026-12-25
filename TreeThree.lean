import TreeThree.OpeningSixCap
import TreeThree.SecondThird
import TreeThree.GuardWidth
import TreeThree.PrefixWidth
import TreeThree.GraftWidth
import TreeThree.VectorWidth
import TreeThree.NestWidth
import TreeThree.BinaryDelay
import TreeThree.FourthFan
import TreeThree.OneArm
import TreeThree.StarFinal
import TreeThree.StarListFinal
import TreeThree.MixedList
import TreeThree.SevenKit
import TreeThree.StarObstruction
import TreeThree.SixList
import TreeThree.WordEscape
import TreeThree.SixTests
import TreeThree.SlotMinimum
import TreeThree.TwoRows
import TreeThree.JointBridge
import TreeThree.DoubleStarLayer
import TreeThree.DoubleStarBridge
import TreeThree.MarkedLength
import TreeThree.MiddleLength
import TreeThree.OneSpare
import TreeThree.PairStartSharp
import TreeThree.OneCoverTwo
import TreeThree.UpperStepsBridge
import TreeThree.SideStepsBridge
import TreeThree.SingleSideBridge
import TreeThree.StrictSeedsProbe
import TreeThree.InsideBridge
import TreeThree.InsideNext
import TreeThree.InsideFiveBridge
import TreeThree.FanRows
import TreeThree.AfterSpikeRemaining
import TreeThree.AfterSpikeBridge
import TreeThree.DelayBridge
import TreeThree.SectorLength
import TreeThree.SectorBridge
import TreeThree.TerminalLength
import TreeThree.TerminalBridge
import TreeThree.TaxLeapFinal
import TreeThree.ShiftTax
import TreeThree.TagPeakFirst
import TreeThree.TagExactFinal
import TreeThree.ExtraWidth
import TreeThree.ScoreRun
import TreeThree.TaxNext
import TreeThree.TrioNextAdaptive
import TreeThree.TrioMoreNatural
import TreeThree.PhaseBudget
import TreeThree.DoubleTax
import TreeThree.TrioInterval
import TreeThree.WeakBlock
import TreeThree.Twelve
import TreeThree.ElevenFinal
import TreeThree.Repeated
import TreeThree.TenFinal
import TreeThree.TwinInterval
import TreeThree.PureFinal
import TreeThree.CapFinal
import TreeThree.ShiftBounds
import TreeThree.Spare
import TreeThree.Narrow
import TreeThree.EightLoss
import TreeThree.NineTime
import TreeThree.FifthDelay
import TreeThree.TwoCoordWindow
import TreeThree.FourInterval
import TreeThree.ExtraCapSum
import TreeThree.MustPlay
import TreeThree.LastBlue
import TreeThree.LastCherry
import TreeThree.PhasePaths
import TreeThree.T5Short
import TreeThree.PhaseBounds
import TreeThree.Forced
import TreeThree.PayloadBound
import TreeThree.DFourStrict
import TreeThree.GuardWindow
import TreeThree.Window
import TreeThree.TrimGap
import TreeThree.OpeningCeiling
import TreeThree.OpeningFour
import TreeThree.Bracket
import TreeThree.SpineGap
import TreeThree.Surplus
import TreeThree.Transition
import TreeThree.SortedPairs
import TreeThree.Goucher
import TreeThree.OpeningLift
import TreeThree.MarkerBound
import TreeThree.Horizon
import TreeThree.Front
import TreeThree.Bootstrap
import TreeThree.Strict
import TreeThree.Hundred
import TreeThree.Exact
import TreeThree.Amplify
import TreeThree.Layers
import SharpFiveDigits

namespace TreeThree
open Bound Layers
open CombReplay (tower)
open FriedmanOrderBridge (TREE)

/-- Entirely arithmetic. No TREE, game maximum or unbounded search occurs
in this lower bound for the height. -/
def H := endpoint (Amplify.bound (tower 250))

theorem certificate (r : Nat) : H ≤ TREEn.w r :=
  Layers.height r _ (Amplify.amplified r)

theorem tower_mono {i j : Nat} (h : i ≤ j) : tower i ≤ tower j := by
  induction j with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero h; exact Nat.le_refl _
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le h with rfl|lt
    · exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (show tower j < tower (j+1) from
        Nat.lt_two_pow_self))

theorem guaranteed (r : Nat) : 4 * tower (H-3) - 1 ≤ TREE (r+3) := by
  rw [FriedmanOrderBridge.TREE_eq_native,(TREEn.identity r).2]
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_left 4
    (tower_mono (Nat.sub_le_sub_right (certificate r) 3))) 1

theorem lower : 4 * tower (H-3) - 1 ≤ TREE 3 := guaranteed 0

private theorem short_bound (r k : Nat) (large : 5 ≤ k)
    (fund : ack k k + (2*k-3) ≤ TREEn.w r) :
    4 * tower (ack k k + (2*k-6)) - 1 ≤ TREE (r+3) := by
  rw [FriedmanOrderBridge.TREE_eq_native,(TREEn.identity r).2]
  apply Nat.sub_le_sub_right
  apply Nat.mul_le_mul_left
  apply tower_mono
  omega

private theorem index_large (n : Nat) (big : 10 ≤ n) : 5 ≤ atTurn n := by
  unfold atTurn; omega

/-- A simpler bound for comparison. -/
theorem diagonal_lower (r : Nat) :
    let k := atTurn (tower 250)
    4 * tower (ack k k + (2*k-6)) - 1 ≤ TREE (r+3) :=
  short_bound r _ (index_large _ (Nat.le_trans (by decide : 10 ≤ 250+2)
    (TowerResidues.grow 250))) (diagonal r).1

theorem suffix (r k : Nat) (ok : k+4 ≤ H) :
    TREE (r+3) % 10^k = (4 * tower (k+1) - 1) % 10^k := by
  rw [FriedmanOrderBridge.TREE_eq_native,(TREEn.identity r).2]
  exact SharpFive.digitsStable k _ (by have := certificate r; omega)

#print axioms lower
#print axioms diagonal_lower
#print axioms suffix
#print axioms Residual.three
end TreeThree

namespace TreeThree
open Layers
open CombReplay (tower)
open FriedmanOrderBridge (TREE)

/-- An improved arithmetic lower bound for the height. -/
def H₂ := endpoint (Bootstrap.noncomb (tower 250) (Bootstrap.initial 19))

theorem certificate₂ (r : Nat) : H₂ ≤ TREEn.w r :=
  Layers.height r _ (Bootstrap.floor r)

theorem heightImproves : H < H₂ := endpoint_strict Bootstrap.improves

private theorem height_floor (n : Nat) : n+3 ≤ endpoint (Amplify.bound n) :=
  (Nat.le_add_right _ _).trans (endpoint_ge _)

private theorem largerFloor {a b : Nat} (lo : 3 ≤ a) (h : a < b) :
    4*tower (a-3)-1 < 4*tower (b-3)-1 := by
  have := TREEnDigits.towerStrict (by omega : a-3 < b-3)
  have := TowerResidues.grow (a-3)
  omega

theorem improves : 4*tower (H-3)-1 < 4*tower (H₂-3)-1 :=
  largerFloor (Nat.le_trans (Nat.le_add_left _ _) (height_floor _)) heightImproves

theorem guaranteed₂ (r : Nat) : 4*tower (H₂-3)-1 ≤ TREE (r+3) := by
  rw [FriedmanOrderBridge.TREE_eq_native,(TREEn.identity r).2]
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_left 4
    (tower_mono (Nat.sub_le_sub_right (certificate₂ r) 3))) 1

theorem stronger : 4*tower (H₂-3)-1 ≤ TREE 3 := guaranteed₂ 0

end TreeThree

namespace TreeThree
open Layers
open CombReplay (tower)
open FriedmanOrderBridge (TREE)

/-- The length of each bad history supplies the number of recursive
levels of its successor. This bound is independent of all game maxima. -/
def H₃ := endpoint MarkerBound.floor

theorem certificate₃ (r : Nat) : H₃ ≤ TREEn.w r :=
  Layers.height r _ (MarkerBound.noncombFloor r)

theorem heightImproves₃ : H₂ < H₃ := endpoint_strict MarkerBound.improves

theorem improves₃ : 4*tower (H₂-3)-1 < 4*tower (H₃-3)-1 :=
  largerFloor (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (height_floor _))
    heightImproves.le) heightImproves₃

theorem guaranteed₃ (r : Nat) : 4*tower (H₃-3)-1 ≤ TREE (r+3) := by
  rw [FriedmanOrderBridge.TREE_eq_native,(TREEn.identity r).2]
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_left 4
    (tower_mono (Nat.sub_le_sub_right (certificate₃ r) 3))) 1

theorem stronger₃ : 4*tower (H₃-3)-1 ≤ TREE 3 := guaranteed₃ 0

end TreeThree
