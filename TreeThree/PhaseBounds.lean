import TreeThree.ClockMath
import TreeThree.Ternary
import TreeThree.LowFork
import TreeThree.SafeBoost
import TreeThree.PayloadBound

/-! Arithmetic lower and upper estimates for each unknown phase start.
The two earlier ceilings are strictly below the inherited endgame ceiling.
The upper bound on TREE(3) itself is unchanged here. -/
namespace TreeThree.PhaseBounds
open ClockMath GlobalExchange GoucherRuns
open BinarySplit (v)
open MultiOrder (W)
open FriedmanOrderBridge (TREE)
open Bracket (score)

theorem smallPhase (t : Nat) : binary t ≤ LowFork.finish t :=
  budget closeMono (fun _ => Nat.le_add_right _ _) (fun s _ => LowFork.step s) t

theorem largePhase (t : Nat) : ternary t ≤ Ternary.finish t := by
  refine budget (p:=Ternary.finish) (d:=2) (g:=fun x => Cascade.close (binary x))
    (closeMono.comp binaryMono) (fun _ => Nat.le_add_right _ _) ?_ _
  intro s pos
  exact (Nat.add_le_add_left (closeMono (smallPhase (Ternary.finish s))) 3).trans
    (Ternary.step s pos)

theorem forward (r : Nat) :
    ternary (W r) ≤ v r ∧ binary (v r) ≤ TREEn.u r :=
  ⟨largePhase _,(smallPhase _).trans (LowFork.atV r).le⟩

theorem backward {r b : Nat} (h : TREEn.u r ≤ b) :
    v r ≤ back binary b ∧ W r ≤ back ternary (back binary b) := by
  obtain ⟨f,g⟩ := forward r
  have mid := (binaryInv _ _).mp (g.trans h)
  exact ⟨mid,(ternaryInv _ _).mp (f.trans mid)⟩

def uHigh := PayloadBound.top
def vHigh := back binary uHigh
def wHigh := back ternary vHigh

noncomputable def wLow := SafeBoost.count + 1
noncomputable def vLow := max (ternary wLow) (wLow + weak (wLow-4))
noncomputable def uLow :=
  max (max FanWindow.low (Window.floorAt SafeBoost.count)) (binary vLow)

theorem early : 8 ≤ SafeBoost.count := by unfold SafeBoost.count; omega

theorem floorW : wLow ≤ W 0 := SafeBoost.colour.trans (MultiOrder.funded 0)

theorem floorV : vLow ≤ v 0 := by
  have b : weak (wLow-4) ≤ weak (W 0-4) :=
    FundingTail.peakMono _ (Nat.add_le_add_right (Nat.sub_le_sub_right floorW _) _)
  exact Nat.max_le.mpr ⟨(ternaryMono floorW).trans (forward 0).1,
    (Nat.add_le_add floorW b).trans (Ternary.bound 0)⟩

theorem floorU : uLow ≤ TREEn.u 0 :=
  Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨FanWindow.interval.2.1,(Window.fit early SafeBoost.colour).1⟩,
    (binaryMono floorV).trans (forward 0).2⟩

theorem windows :
    (wLow ≤ W 0 ∧ W 0 ≤ wHigh) ∧ (vLow ≤ v 0 ∧ v 0 ≤ vHigh) ∧
    (uLow ≤ TREEn.u 0 ∧ TREEn.u 0 ≤ uHigh) := by
  have a := PayloadBound.interval.2.1
  obtain ⟨b,c⟩ := backward a
  exact ⟨⟨floorW,c⟩,⟨floorV,b⟩,floorU,a⟩

theorem ceilings : wHigh < vHigh ∧ vHigh < uHigh := by
  have w : 8 ≤ wHigh := (early.trans (Nat.le_succ _)).trans (floorW.trans windows.1.2)
  have f : ternary wHigh ≤ vHigh := (ternaryInv _ _).mpr (Nat.le_refl _)
  have g : binary vHigh ≤ uHigh := (binaryInv _ _).mpr (Nat.le_refl _)
  have lt := ((ternaryLarge wHigh).2 (by omega)).trans_le f
  exact ⟨lt,((binaryLarge vHigh).2 (by omega)).trans_le g⟩

theorem bounds :
    SafeBoost.count + weak SafeBoost.count ≤ score uLow ∧
    score FanWindow.low ≤ score uLow ∧ score uLow ≤ TREE 3 ∧
    TREE 3 ≤ score uHigh ∧ score uHigh ≤ PayloadBound.limit := by
  have h := (Window.sandwich early SafeBoost.colour).2.1
  have lo : Window.floorAt SafeBoost.count ≤ uLow :=
    (Nat.le_max_right _ _).trans (Nat.le_max_left _ _)
  have old : FanWindow.low ≤ uLow := (Nat.le_max_left _ _).trans (Nat.le_max_left _ _)
  refine ⟨h.trans (Bracket.mono lo),Bracket.mono old,?_,
    PayloadBound.bounds.2.2.1,PayloadBound.bounds.2.2.2.2.1⟩
  rw [Bracket.formula]
  exact Bracket.mono floorU

#print axioms forward
#print axioms backward
#print axioms windows
#print axioms ceilings
#print axioms bounds
end TreeThree.PhaseBounds
