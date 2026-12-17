import TreeThree.UpperGame
import TreeThree.UpperCollapse
import TreeThree.UpperBridge
import TreeThree.UpperDescent
import TreeThree.Packed

/-! An unconditional arithmetic ceiling and a product identity with
an explicit horizon. No bound from the tree maximum is used in the
definition of either integer. -/
namespace TreeThree.Horizon
open Upper
open FriedmanOrderBridge (TREE)

theorem native : StandardTree.TREE 3 + 1 ≤ B three 1 := by
  apply upperOf descent
  intro xs legal
  obtain ⟨play,ok⟩ := encoded legal
  exact ⟨_,play,ok,List.length_map _⟩

theorem reduced : StandardTree.TREE 3 + 1 ≤ B D 3 :=
  collapsed descent

def limit := min (B three 1) (B D 3) - 1

theorem upper : TREE 3 ≤ limit := by
  rw [FriedmanOrderBridge.TREE_eq_native,limit]
  have h := native
  have r := reduced
  omega

/-- An arithmetic identity. The intermediate integer has a digit block
for every possible aggregate of the pairwise conflict tests. -/
theorem packed : TREE 3 = Packed.value limit := by
  apply Packed.formula
  rw [←FriedmanOrderBridge.TREE_eq_native]
  exact upper

#print axioms upper
#print axioms packed
end TreeThree.Horizon
