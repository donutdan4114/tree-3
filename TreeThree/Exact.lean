import TreeThree.Search
import TreeThree.Collapse
import TreeThree.Patterns

namespace Residual
open MultiOrder CombReplay

def test (r : Nat) (T : TreeResearch.Tree (r+2)) : Bool :=
  !(decide (∀ i, T.colour i = designated r)) || Patterns.test (flat T)

theorem test_iff (r : Nat) (T : TreeResearch.Tree (r+2)) :
    test r T = true ↔ Collapse.external r T := by
  rw [test,Bool.or_eq_true,Patterns.test_iff]
  simp only [Collapse.external,Only,not_and_or,Bool.not_eq_true',decide_eq_false_iff_not]

/-- A total executable program. The search stops before the terminal tower. -/
def turns (r : Nat) := Search.solve 2 (test r)

theorem turns_spec (r : Nat) : TREEn.w r = 2 + turns r := by
  rw [Collapse.height,turns,Search.correct,Search.rank]
  have e : (fun T => test r T = true) = Collapse.external r :=
    funext fun T => propext (test_iff r T)
  rw [e]

theorem formula (r : Nat) :
    FriedmanOrderBridge.TREE (r+3) = 4 * tower (turns r - 1) - 1 := by
  rw [FriedmanOrderBridge.TREE_eq_native,(TREEn.identity r).2,turns_spec]
  unfold TowerResidues.last
  rw [show 2 + turns r - 3 = turns r - 1 by omega]

theorem three : FriedmanOrderBridge.TREE 3 = 4 * tower (turns 0 - 1) - 1 := formula 0

#print axioms three
end Residual
