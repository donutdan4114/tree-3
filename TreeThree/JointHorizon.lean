import TreeThree.JointBound
import TreeThree.Horizon

/-! Two applications of the shared budget recursion, one from the
initial move and one from the collapsed two-colour game. -/
namespace TreeThree.Joint
open Upper TreeResearch
open FriedmanOrderBridge (TREE)

theorem native : StandardTree.TREE 3 + 1 ≤ bound three 1 := by
  obtain ⟨⟨xs,good,len⟩,_⟩ := StandardTree.specification 3
  obtain ⟨play,ok⟩ := encoded good
  have h := cap (p:=three) (n:=1) (k:=xs.length) ⟨_,play,ok,List.length_map _⟩
  omega

theorem two {xs : List (Tree 2)} (h : TreeLegal 2 xs) :
    xs.length+2 ≤ bound D 3 := by
  cases xs with
  | nil => exact Nat.le_trans (by decide : 2 ≤ 3) (base D 3)
  | cons S xs =>
    obtain ⟨X,Y,forbid⟩ := Upper.Collapse.forbidden S h.1
    have lim := cap (Upper.Collapse.sequence h.2.2 (fun T ht => forbid T (h.2.1 T ht)))
    change 3 + xs.length ≤ bound D 3 at lim
    rw [List.length_cons]
    omega

theorem reduced : StandardTree.TREE 3 + 1 ≤ bound D 3 := by
  obtain ⟨⟨xs,h,_,size⟩,_⟩ := GlobalExchange.peakSpec 2 (fun _ : Tree 2 => True)
  have lim := two h
  have start : StandardTree.TREE 3 = 1 + GlobalExchange.peak 2 (fun _ : Tree 2 => True) :=
    OpeningEquivalence.exactOpening 2
  omega

def limit := min (bound three 1) (bound D 3) - 1

theorem upper : TREE 3 ≤ limit := by
  rw [FriedmanOrderBridge.TREE_eq_native,limit]
  have h := native
  have r := reduced
  omega

theorem comparison : TREE 3 ≤ limit ∧ limit ≤ Horizon.limit := by
  refine ⟨upper,?_⟩
  have first := le three 1
  have second := le D 3
  unfold limit Horizon.limit
  omega

theorem packed : TREE 3 = Packed.value limit := by
  apply Packed.formula
  rw [←FriedmanOrderBridge.TREE_eq_native]
  exact upper

#print axioms comparison
#print axioms packed
end TreeThree.Joint
