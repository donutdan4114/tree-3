import Transfer
import Reverse
import Compare
import TreeBounds
import TreeThree.TrioInterval

/-! Cross-check the two finite games, then use both pairs of bounds
in a single statement about the order formulation of Friedman's game. -/
namespace TreeBounds.Linked
open GlobalExchange (peakSpec)
open Compare (improved oldInput step)

theorem colours (k : ℕ) : TREE k = FriedmanOrderBridge.TREE k :=
  Nat.le_antisymm (Transfer.le k) (Reverse.le k)

theorem oneColour (k : ℕ) : tree k = TreeThree.GoucherRuns.weak k := by
  have w := peakSpec (k+1) (fun _ : TreeResearch.Tree 1 => True)
  apply Nat.le_antisymm
  · obtain ⟨xs, ⟨fit, bad⟩, len⟩ := (tree_spec k).1
    have cap := w.2 _ (Transfer.legal fit bad) (fun _ _ => trivial)
    rwa [List.length_map, len] at cap
  · obtain ⟨xs, h, _, e⟩ := w.1
    exact (tree_spec k).2 _ ⟨_, Reverse.history h, by rw [List.length_map, e]; rfl⟩

theorem weakThree : tree 3 = 844424930131960 :=
  (oneColour 3).trans TreeThree.WeakExact.value

theorem rowCount : Ladder.depth = 422212465065981 := by
  unfold Ladder.depth
  rw [weakThree]

private theorem combine {l a n h c : ℕ} (ll : l ≤ n) (la : a < n) (rh : n ≤ h) (rc : n < c) :
    max l (a+1) ≤ n ∧ n ≤ min h (c-1) :=
  ⟨max_le ll la, le_min rh (Nat.le_sub_one_of_lt rc)⟩

theorem interval :
    max TreeThree.Trio.lower (improved+1) ≤ FriedmanOrderBridge.TREE 3 ∧
    FriedmanOrderBridge.TREE 3 ≤ min TreeThree.SelfPaid.high (Compare.F (Compare.F 3)-1) := by
  have low := Compare.comparison.2.2.2.2
  have high : TREE 3 < Compare.F (Compare.F 3) := Standard.upper_bound_TREE_three
  rw [colours] at low high
  exact combine TreeThree.Trio.lowerBound low TreeThree.SelfPaid.upper high

theorem direct :
    Compare.F oldInput < Standard.F 6 (Compare.F oldInput) ∧
    Standard.F 6 (Compare.F oldInput) < step (Compare.F oldInput) ∧
    Ladder.size + step (Compare.F oldInput) ≤ improved ∧
    improved < FriedmanOrderBridge.TREE 3 := by
  rw [← colours]
  exact Compare.comparison.2

#check interval
#check direct
#check weakThree
#check rowCount
#print axioms colours
#print axioms oneColour
#print axioms weakThree
#print axioms rowCount
#print axioms interval
#print axioms direct

end TreeBounds.Linked
