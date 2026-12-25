import TreeThree.AfterSpikeFixed

/-! Recover the first nine triples in a common colour frame, with the
same side choice at positions six through nine. -/
noncomputable section
namespace TreeThree.AfterSpike
open TreeResearch GlobalExchange FundingShapes
open QuadPhase (Trio cost)
open MixOrder (Both)
open StarWarm (leaves)
open FriedmanOrderBridge (TREE)
open StarBridge (Same image imageOrder)
open Shift (Payload)
open UpperSteps (term double)
open SingleSide (label)
open Inside (eighth)
variable {d : Fin 3} {a : Fin 2} {w : Bi} {i : Nat} {x y : Trio}
  {xs : List Trio} {moves pre part post : List (Tree 3)}

private theorem lookup (links : List.Forall₂ (fun z U => Same (image d a w z) U) xs part)
    (pos : xs[i]? = some x) : ∃ U, (part++post)[i]? = some U ∧ Same (image d a w x) U := by
  induction links generalizing i with
  | nil => simp at pos
  | @cons z U zs us h _ ih =>
    cases i with
    | zero =>
      obtain rfl : z = x := Option.some.inj pos
      exact ⟨U,rfl,h⟩
    | succ j => exact ih (i:=j) pos

def Located (moves : List (Tree 3)) (d : Fin 3) (a : Fin 2) (w : Bi)
    (i : Nat) (y : Trio) : Prop :=
  ∃ U, moves[844424930131971+i]? = some U ∧ U.n = 844424930131972+i ∧
    Same (image d a w y) U

theorem position (p : Payload w) (h : moves = pre ++ (part ++ post))
    (size : pre.length = 844424930131971)
    (links : List.Forall₂ (fun z U => Same (image d a w z) U) xs part)
    (pos : xs[i]? = some x) (both : Both x y) (price : cost y = Trio.initial+i) :
    Located moves d a w i y := by
  obtain ⟨U,idx,q⟩ := lookup (post:=post) links pos
  have same : Same (image d a w y) U :=
    ⟨ProfileTrees.law.trans ((imageOrder d a p).mpr both.2) q.1,
      ProfileTrees.law.trans q.2 ((imageOrder d a p).mpr both.1)⟩
  have sz := le_antisymm (ProfileTrees.mono same.2) (ProfileTrees.mono same.1)
  rw [StarBridge.imageSize _ _ p,price] at sz
  refine ⟨U,?_,?_,same⟩
  · rw [h,List.getElem?_append_right (by omega),size,Nat.add_sub_cancel_left]
    exact idx
  unfold Trio.initial at sz
  omega

theorem allNine (legal : TreeLegal 1 moves) (opt : moves.length = TREE 3) :
    ∃ (d : Fin 3) (a : Fin 2) (w : Bi) (b : Bool), Payload w ∧
      Located moves d a w 0 StarChoice.candidate ∧
      Located moves d a w 1 (TwoRows.row false) ∧
      Located moves d a w 2 (JointForce.thirdRow (leaves-1) false) ∧
      Located moves d a w 3 (term (leaves-1) (double (leaves-1))) ∧
      Located moves d a w 4 (term (leaves-1) (FiveRows.side (leaves-1))) ∧
      Located moves d a w 5 (term (leaves-1) (label (leaves-1) (!b) 3)) ∧
      Located moves d a w 6 (term (leaves-1) (label (leaves-1) b 4)) ∧
      Located moves d a w 7 (eighth (leaves-2) b) ∧
      Located moves d a w 8 (ninth (leaves-2) b) := by
  obtain ⟨x,xs,play,ok,len,d,a,w,p,pre,T,ts,post,e,size,links,_,_⟩ :=
    StarBridge.block legal opt
  have o := TrioNext.ofMaximum (TrioMore.tripleSpec _) play ok len
  have ht : 42 ≤ Trio.initial := by decide
  have reach := BinaryDelay.reach ht
  have long := BinaryDelay.length ht o
  cases xs with
  | nil => rw [List.length_cons,List.length_nil] at long; omega
  | cons y ys =>
    obtain ⟨b,z,u,v,g,j,q,r,tail,rfl,six,seven,eight,nine⟩ := four (n:=leaves-2) rfl o
    have three : Both z (JointForce.thirdRow (leaves-1) false) := DoubleStar.third rfl o
    have four' := UpperSteps.fourth (k:=leaves-1) rfl o
    have five := SideSteps.fifth (k:=leaves-1) rfl o
    exact ⟨d,a,w,b,p,
      position p e size links rfl (StarOpening.first o) StarChoice.candidateCost,
      position p e size links rfl (JointForce.second o) (TwoRows.rowCost false),
      position p e size links rfl three (JointForce.thirdCost rfl false),
      position p e size links rfl four' (UpperSteps.fourthCost rfl),
      position p e size links rfl five (SideSteps.fifthCost rfl),
      position p e size links rfl six (SingleSide.pairCost rfl _ (by decide)),
      position p e size links rfl seven (SingleSide.pairCost rfl _ (by decide)),
      position p e size links rfl eight (Inside.eighthSize rfl _),
      position p e size links rfl nine (ninthSize rfl _)⟩

theorem uppercase (legal : TreeLegal 1 moves) (opt : moves.length = TREE 3) :
    ∃ (d : Fin 3) (a : Fin 2) (w : Bi) (b : Bool) (Y Z Q R : Tree 3), Payload w ∧
      moves[844424930131976]? = some Y ∧ Y.n = 844424930131977 ∧
      Same (image d a w (term (leaves-1) (label (leaves-1) (!b) 3))) Y ∧
      moves[844424930131977]? = some Z ∧ Z.n = 844424930131978 ∧
      Same (image d a w (term (leaves-1) (label (leaves-1) b 4))) Z ∧
      moves[844424930131978]? = some Q ∧ Q.n = 844424930131979 ∧
      Same (image d a w (eighth (leaves-2) b)) Q ∧
      moves[844424930131979]? = some R ∧ R.n = 844424930131980 ∧
      Same (image d a w (ninth (leaves-2) b)) R := by
  obtain ⟨d,a,w,b,p,_,_,_,_,_,⟨Y,i,s,h⟩,⟨Z,j,t,k⟩,⟨Q,l,u,m⟩,R,r,v,e⟩ := allNine legal opt
  exact ⟨d,a,w,b,Y,Z,Q,R,p,i,s,h,j,t,k,l,u,m,r,v,e⟩

#print axioms position
#print axioms allNine
#print axioms uppercase
end TreeThree.AfterSpike
end
