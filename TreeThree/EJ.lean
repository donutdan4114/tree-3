import TreeThree.EJCode
import TreeThree.EJPreludeSize
import TreeThree.EJPreludeSafe

/-! One grouped construction handles both three-armed J patterns
and also L₂, whose forbidden pattern directly rules out a mixed old
child next to another old child. -/
namespace TreeThree.EJ
open NativeBranches FundingShapes EJPrelude
open Opening (after)
open OpeningHC (D E₀)
open Small (hit E)

theorem bodySize (p : Plan) : (body p).nodes.length ≤ 5 * (before p).nodes.length := by
  cases p with
  | pure k =>
    have bound : (EChain.star k).nodes.length = k+1 := EChain.rawStar _
    rw [body,before,markerSize,bound]
    omega
  | mixed x => exact buildCost x

theorem budget {T : Small.Bi} (ht : after hit E₀ T) (d : Nat) :
    (code d T).nodes.length ≤ 5*T.n+d := by
  have := bodySize (plan T)
  rw [planSize ht] at this
  rw [code,padded]
  omega

theorem size {T : Small.Bi} (ht : after hit E₀ T) (d : Nat) :
    (code d T).nodes.length ≤ 5*T.n+1+d := by
  have := budget ht d
  omega

theorem safe {P T : Small.Bi}
    (p : P ∈ OpeningFour.groupJ ++ [OpeningFour.four .bent 1 1 1 0])
    (ht : after hit E₀ T) (no : ¬ E P T) (d : Nat) : Safe (code d T) := by
  apply safeStem
  have g := good p ht no
  generalize plan T = s at *
  cases s with
  | pure k => exact markerSafe k
  | mixed x => exact buildSafe g

theorem accepts {T : Small.Bi} (ht : after hit E₀ T) (d : Nat) :
    after hit D (real (code d T)) := by
  apply afterStem
  have h := planMark ht
  generalize plan T = s at *
  cases s with
  | pure k => exact markerAfter k
  | mixed x => exact buildAfter h

#print axioms budget
#print axioms safe
#print axioms accepts
end TreeThree.EJ
