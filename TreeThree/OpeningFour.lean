import TreeThree.OpeningTable
import TreeThree.OpeningRename

/-! The comparison left by OpeningTwo can be made separately for the
fourteen rows, working at turn five. This is an exact decomposition.
No assumption on the length of any particular continuation is used. -/
namespace TreeThree.OpeningFour
open TreeResearch GlobalExchange Small Opening Alphabet
open OpeningHC (D E₀)
open FriedmanOrderBridge (TREE)

theorem length : menu.length = 14 := rfl

theorem valid {P : Bi} (m : P ∈ menu) : P.n = 4 ∧ after hit E₀ P :=
  Fourth.valid certified m

theorem cover {T : Bi} (size : T.n ≤ 4) (h : after hit E₀ T) :
    ∃ P ∈ menu, E T P := Fourth.cover small large size h

noncomputable def residual (P : Bi) := peak 5 (fun T => after hit E₀ T ∧ ¬ E P T)

theorem split (n : Nat) :
    score hit E₀ ≤ n ↔ ∀ P ∈ menu, 1 + residual P ≤ n :=
  Fourth.split valid cover n

theorem oneOpening (h : ∀ P ∈ menu, 1 + residual P ≤ score hit D) :
    TREE 3 = 3 + score OpeningLift.anyTree D ∧ TREEn.u 0 = 4 + score (Front.allow 0) D :=
  OpeningTwo.ifD ((split _).mpr h)

#print axioms valid
#print axioms cover
#print axioms split
#print axioms oneOpening
end TreeThree.OpeningFour
