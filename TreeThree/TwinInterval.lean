import TreeThree.UpperGhost
import TreeThree.PureFinal
import TreeThree.TwinFinal

/-! Certified interval with the current lower bound and the rounded
upper bound. The two strict comparisons are with the preceding bounds
inside this project. -/
namespace TreeThree.Twin
open FriedmanOrderBridge (TREE)
open MarkerGrowth (iterate)
open UpperGhost (rounded top)
open HyperFinal (current)
open PureFinal (lower)

theorem interval :
    current + PureLevels.R (4+2^999) current < lower ∧
    lower ≤ TREE 3 ∧ TREE 3 ≤ rounded ∧ rounded ≤ top ∧
    top + 6 = FourLabels.middle ∧
    iterate CapIter.diagonal (FourLabels.middle / 8) rounded <
      CapIter.ceiling CapHeight.rounds :=
  ⟨PureFinal.fixed.1,PureFinal.fixed.2,UpperGhost.rounding.2.1,
    UpperGhost.rounding.2.2,UpperGhost.upper.2,UpperGhost.roundedJump⟩

#print axioms interval
end TreeThree.Twin
