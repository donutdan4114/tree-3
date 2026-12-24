import TreeThree.UpperIter
import TreeThree.UpperShift

/-! All four projected languages pay for the same number of shifts. -/
namespace TreeThree.UpperIter
open FriedmanOrderBridge (TREE)
open MarkerGrowth (iterate)
open UpperShift (count)

theorem budget {k} (pos : 0 < k) (paid : k ≤ count) :
    TREE 3 ≤ cap k ∧ iterate raise k (cap k) ≤ FourLabels.limit :=
  bound pos (fun r => UpperShift.room r paid)

theorem enclosure :
    TREE 3 ≤ rounded count ∧ rounded count ≤ cap count ∧
    iterate raise count (cap count) ≤ FourLabels.limit := by
  have large := UpperShift.large
  obtain ⟨l,h⟩ := budget (by omega) (le_refl count)
  exact ⟨(round l).1,(round l).2,h⟩

theorem gap :
    iterate raise (count-1) (rounded count) ≤ UpperGhost.rounded ∧
    iterate raise (count-2) (rounded count) + 6 ≤ UpperGhost.rounded ∧
    iterate ClockMath.binary (count-1) (rounded count) < UpperGhost.rounded ∧
    iterate CapIter.diagonal (count-1) (rounded count) < UpperGhost.rounded := by
  have large := UpperShift.large
  obtain ⟨l,h⟩ := budget (by omega) (le_refl count)
  exact distance l h (by omega)

theorem improvement : TREE 3 ≤ rounded count ∧ rounded count < UpperGhost.rounded := by
  have a := many (count-2) (rounded count)
  have b := gap.2.1
  exact ⟨enclosure.1,by omega⟩

#print axioms enclosure
#print axioms gap
#print axioms improvement
end TreeThree.UpperIter
