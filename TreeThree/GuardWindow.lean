import TreeThree.Window
import TreeThree.Guard

/-! Retain every previous lower test when adding the guard construction.
The expression compared strictly is the explicit weak-function bound. -/
namespace TreeThree.GuardWindow
open Bracket GoucherRuns
open FriedmanOrderBridge (TREE)

noncomputable def low := max Window.raised (Window.floorAt Guard.count)

theorem stronger : AfterBand.count + weak AfterBand.count < Guard.count := by
  obtain ⟨a,b,c,d,e,f,g,h,_⟩ := Guard.distance
  have le : Guard.prior ≤ Guard.prior * 2^Guard.prior :=
    Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  change Guard.prior < _
  omega

theorem large : 8 ≤ Guard.count :=
  enough.trans (Window.largeCount.le.trans ((Nat.le_add_right _ _).trans stronger.le))

theorem interval :
    Window.raised ≤ low ∧ low ≤ TREEn.u 0 ∧ TREEn.u 0 ≤ Window.top := by
  have h := Window.fit large Guard.colour
  exact ⟨Nat.le_max_left _ _,Nat.max_le.mpr ⟨Window.interval.1,h.1⟩,h.2⟩

theorem bounds :
    AfterBand.count + weak AfterBand.count < Guard.count + weak Guard.count ∧
    Guard.count + weak Guard.count ≤ score low ∧
    score Window.raised ≤ score low ∧ score low ≤ TREE 3 ∧
    TREE 3 ≤ score Window.top ∧ score Window.top ≤ score OpeningCeiling.high := by
  obtain ⟨_,f,_,hi,cmp⟩ := Window.sandwich large Guard.colour
  refine ⟨Guard.comparison.1,f.trans (mono (Nat.le_max_right _ _)),mono interval.1,?_,hi,cmp⟩
  rw [formula]
  exact mono interval.2.1

#print axioms stronger
#print axioms interval
#print axioms bounds
end TreeThree.GuardWindow
