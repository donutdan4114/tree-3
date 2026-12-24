import TreeThree.StarForms
import TreeThree.StarTypes

/-! The minimum protected condition for the preliminary sequence.
Apart from the opening every arm must contain one of the three tests. -/
noncomputable section
namespace TreeThree.UnaryCube
open TreeResearch
open ProfileTrees (E)
open RayShape (bush)
open QuadPhase (Trio)

def Good (k : Nat) (x : Trio) :=
  StarSpare.High (bush (k+1)) x ∧ (StarTypes.Two (bush (k+2)) x ∨
    ∀ i, E (bush (k+2)) (x i) ∨ E (StarForms.Elong (k+1)) (x i) ∨
      E (StarWarm.graft 2 (bush (k+1))) (x i))

end TreeThree.UnaryCube
end
