import TreeThree.WeakQSShape
import TreeThree.WeakQSCount

/-! Strict upper bounds in the one-colour game for U(K(1,2)) at
turn five and for U(K(2,2)) after two unary steps above a cherry. -/
namespace TreeThree.WeakQS
open TreeResearch
open NativeBranches (Enters)
open NativeComb (Mono leaf compose ident leafAt)
open CompilerMarkers (pair sizePair)
open MarkerRank (stem unary)
open BinaryBudget (BinaryCode)
open GreenStem (Run path branch pathSize)
open WeakTree


variable {xs : List Mono}

theorem smallBound (ok : Run 6 xs)
    (all : ∀ X ∈ xs, BinaryCode X ∧ ¬ Enters (branch 1 0 1) X) :
    6+xs.length ≤ 211106232532988 := by
  obtain ⟨us,p,n⟩ := project stemFamily ok
    (fun X m => smallShape (all X m).1 (all X m).2)
  rw [←n]
  exact bound p (by decide)

theorem largeBound (ok : Run 7 xs)
    (all : ∀ X ∈ xs, BinaryCode X ∧ ¬ Enters tall X ∧ ¬ Enters (branch 1 1 1) X) :
    7+xs.length ≤ 211106232532988 := by
  obtain ⟨us,p,n⟩ := project forkFamily ok
    (fun X m => largeShape (all X m).1 (all X m).2.1 (all X m).2.2)
  rw [←n]
  exact bound p le_rfl

theorem small (ok : Run 6 xs)
    (all : ∀ X ∈ xs, BinaryCode X ∧ ¬ Enters (branch 1 0 1) X) :
    6+xs.length < 844424930131964 :=
  Nat.lt_of_le_of_lt (smallBound ok all) (by decide)

theorem large (ok : Run 7 xs)
    (all : ∀ X ∈ xs, BinaryCode X ∧ ¬ Enters tall X ∧ ¬ Enters (branch 1 1 1) X) :
    7+xs.length < 844424930131964 :=
  Nat.lt_of_le_of_lt (largeBound ok all) (by decide)

#print axioms small
#print axioms large
end TreeThree.WeakQS
