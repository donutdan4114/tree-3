import TreeThree.Tuples
import TreeThree.Fixed
import TreeThree.CombUpper

namespace TreeThree.Comb
open CombLevels GlobalExchange

/-- Exact optimum within a single layer, including zero and one turn. -/
theorem layer (m t : Nat) : t + peak t (Fixed.layer m) = Layers.step m t :=
  Fixed.exactLayer GeneralLex.sharp m t

/-- At the largest initially affordable fork count, higher counts
cannot help even when the budget later increases. -/
theorem top (t : Nat) :
    t + peak t (Fixed.atLeast (Layers.top t)) = Layers.step (Layers.top t) t :=
  Fixed.exactTop GeneralLex.sharp t

theorem interval (t : Nat) (big : 9 ≤ t) :
    Layers.endpoint t ≤ t + peak t ThreeOrMore ∧
    t + peak t ThreeOrMore ≤ 6 + Bound.ack (t-3) (t-7) := by
  refine ⟨?_, CombUpper.bound GeneralLex.sharp t big⟩
  obtain ⟨xs,ok,mem,len⟩ := Layers.attainable t
  rw [← len]
  exact Nat.add_le_add_left (peakSpec t ThreeOrMore |>.2 xs ok mem) _

theorem heightInterval (r : Nat) :
    Layers.endpoint (TREEn.u r) ≤ TREEn.w r ∧
    TREEn.w r ≤ 6 + Bound.ack (TREEn.u r - 3) (TREEn.u r - 7) := by
  apply interval
  unfold TREEn.u
  have := MultiOrder.large r
  have := TowerResidues.grow 250
  omega

end TreeThree.Comb
