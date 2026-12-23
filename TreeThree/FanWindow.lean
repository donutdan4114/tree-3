import TreeThree.GuardWindow
import TreeThree.FanGuard

/-! Retain every previous lower test when adding the variable-width construction.
The expression compared strictly is the explicit weak-function bound. -/
namespace TreeThree.FanWindow
open Bracket GoucherRuns
open FriedmanOrderBridge (TREE)

noncomputable def low := max GuardWindow.low (Window.floorAt FanGuard.count)

theorem stronger : Guard.count + weak Guard.count < FanGuard.count := by
  obtain ⟨a,b,c,d,e,f,g,h,i,_⟩ := FanGuard.distance
  have le : FanGuard.prior ≤ FanGuard.prior * 2^FanGuard.prior :=
    Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  change FanGuard.prior < _
  omega

theorem large : 8 ≤ FanGuard.count :=
  GuardWindow.large.trans ((Nat.le_add_right _ _).trans stronger.le)

theorem interval :
    GuardWindow.low ≤ low ∧ low ≤ TREEn.u 0 ∧ TREEn.u 0 ≤ Window.top := by
  have h := Window.fit large FanGuard.colour
  exact ⟨Nat.le_max_left _ _,Nat.max_le.mpr ⟨GuardWindow.interval.2.1,h.1⟩,h.2⟩

theorem bounds :
    Guard.count + weak Guard.count < FanGuard.count + weak FanGuard.count ∧
    FanGuard.count + weak FanGuard.count ≤ score low ∧
    score GuardWindow.low ≤ score low ∧ score low ≤ TREE 3 ∧
    TREE 3 ≤ score Window.top ∧ score Window.top ≤ score OpeningCeiling.high := by
  obtain ⟨_,f,_,hi,cmp⟩ := Window.sandwich large FanGuard.colour
  refine ⟨FanGuard.comparison.1,f.trans (mono (Nat.le_max_right _ _)),mono interval.1,?_,hi,cmp⟩
  rw [formula]
  exact mono interval.2.1

#print axioms stronger
#print axioms interval
#print axioms bounds
end TreeThree.FanWindow
