import TreeThree.OpeningTable

/-! The four-vertex patterns used to separate the first eight rows after E₀.
Their order agrees with OpeningFour.chains. -/
namespace TreeThree.EPrelude
open TreeResearch Small Opening OpeningFour
open OpeningHC (D)

def blocker := four .stem 0 1 1 1

def targets : List Bi :=
  [four .path 0 1 1 1, four .path 1 0 1 1, four .path 1 1 0 1, four .path 1 1 1 0,
   four .star 1 0 0 0, four .stem 1 1 0 0, four .bent 1 0 0 1, four .bent 1 0 1 0]

def Prepared (Q : Bi) : Prop :=
  ∃ xs : List Bi, xs.length = 15 ∧ TreeLegal 4 xs ∧
    ∀ T ∈ xs, after hit D T ∧ (E blocker T ∨ E Q T)

end TreeThree.EPrelude
