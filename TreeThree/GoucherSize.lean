import TreeThree.GoucherShape

/-! Exact vertex counts and a blue witness for each nonempty stage. -/
namespace TreeThree.GoucherSize
open NativeBranches FundingShapes FundingTail GoucherShape
open NativeComb (Mono)

private theorem sizeGraft {n : Nat} (c : Fin 2) (ks : Fin n → Bi) :
    (graft c ks).nodes.length =
      1 + ((List.finRange n).map (fun i => (ks i).nodes.length)).sum := by
  simp [graft,childAddresses,List.length_flatMap,List.map_map,Nat.add_comm,Function.comp_def]

private theorem sumAppend (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,Nat.add_assoc]

private theorem branches (n a : Nat) :
    ((List.finRange n).map (fun i => if i.val < a then 2 else 1)).sum = n + min a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ_last,List.map_append,List.map_map,sumAppend]
    simp only [Function.comp_def,Fin.coe_castSucc,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Fin.val_last,ih]
    split <;> omega

theorem bodySize (a b : Nat) (X : Mono) :
    (body a b X).nodes.length = 1+2*a+b+X.nodes.length := by
  have sizes : (fun i : Fin (a+b) => (kids a b X i.castSucc).nodes.length) =
      (fun i => if i.val < a then 2 else 1) := by
    funext i
    simp only [kids,Fin.coe_castSucc,if_pos i.isLt]
    split <;> rfl
  have last : kids a b X (Fin.last (a+b)) = pureC X := by
    simp [kids,Fin.val_last,Nat.not_lt_of_ge (Nat.le_add_right a b)]
  rw [body,sizeGraft,List.finRange_succ_last,List.map_append,List.map_map,sumAppend]
  simp only [Function.comp_def,sizes,branches,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,last,pureC]
  omega

theorem crownSize (a b : Nat) (X : Mono) :
    (crown a b X).nodes.length = 2+2*a+b+X.nodes.length := by
  rw [crown,unary,sizeGraft]
  simp [List.finRange,List.ofFn_succ,bodySize]
  omega

private theorem viaChild {n : Nat} (c : Fin 2) (ks : Fin n → Bi) (i : Fin n)
    (h : hasB (real (ks i))) : hasB (real (graft c ks)) := by
  obtain ⟨j,hj⟩ := h
  let u := address (ks i) j
  have mem : [i.val] ++ u ∈ (graft c ks).nodes :=
    (atArm c ks i u).mpr (addressMem _ j)
  refine ⟨number _ _ mem,?_⟩
  change (graft c ks).colour (address _ (number _ _ mem)) = B
  rw [numberSpec,labelArm]
  exact hj

theorem bodyMark {a b : Nat} {X : Mono} (h : 0 < a+b) : hasB (real (body a b X)) := by
  apply viaChild C (kids a b X) ⟨0,by omega⟩
  have root : (kids a b X ⟨0,by omega⟩).colour [] = B := by
    simp only [kids,if_pos h]
    split <;> rfl
  let T := kids a b X ⟨0,by omega⟩
  refine ⟨number T [] T.root,?_⟩
  change T.colour (address T (number T [] T.root)) = B
  rw [numberSpec]
  exact root

theorem crownMark {a b : Nat} {X : Mono} (h : 0 < a+b) : hasB (real (crown a b X)) :=
  viaChild C (fun _ : Fin 1 => body a b X) 0 (bodyMark h)

#print axioms bodySize
#print axioms crownSize
#print axioms bodyMark
#print axioms crownMark
end TreeThree.GoucherSize
