import FiniteUncoveredNative
import FiniteCalibration
import FiniteStatement
import FamilyMissingColour
import FamilyCalibration
import FinitePrimality
import SharpFiveAll
import SharpFiveTree

/-! Inspection targets. The three statements below restate the research claims
independently of the internal abbreviations used by the new reductions. -/
example : ∀ n : Nat, 3 ≤ n → ∃ w : Nat, CombReplay.tower 250 ≤ w ∧
    FriedmanOrderBridge.TREE n = 4 * CombReplay.tower (w - 3) - 1 :=
  AllTreeArithmetic.orderIdentity

example : ¬ ∃ n : Nat, 2 < n ∧ Nat.Prime (StandardTree.TREE n) :=
  FinitePrimality.noPrimeTree

example : ¬ ∃ n : Nat, 1 < n ∧ Nat.Prime (StandardTree.TREE n + 1) :=
  FinitePrimality.noPrimeSuccessor

#check AllTreeArithmetic.identity
#check AllTreeArithmetic.orderIdentity
#check FinitePrimality.noPrimeTree
#check FinitePrimality.noPrimeSuccessor
#check SharpFive.valuation
#check SharpFive.digitsChange
#check SharpFive.All.hundred
#print axioms AllTreeArithmetic.identity
#print axioms FinitePrimality.noPrimeTree
#print axioms FinitePrimality.noPrimeSuccessor
#print axioms SharpFive.All.hundred

#check FiniteUncoveredNative.classification
#print axioms FiniteUncoveredNative.classification
