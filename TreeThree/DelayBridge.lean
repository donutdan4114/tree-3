import TreeThree.DelayBridgeFixed

/-! Carry the first eleven positions of the optimal Three block into
one common colour frame. The eleventh has an unresolved free arm. -/
noncomputable section
namespace TreeThree.AfterSpike
open TreeResearch GlobalExchange FundingShapes
open QuadPhase (Trio cost)
open MixOrder (Both)
open StarWarm (leaves)
open FriedmanOrderBridge (TREE)
open StarBridge (Same image)
open TreeThree.Shift (Payload)
open UpperSteps (term double)
open SingleSide (label)
open Inside (eighth)
open PairStart (Big)
variable {d : Fin 3} {a : Fin 2} {w : Bi} {i : Nat} {x : Trio}
  {xs : List Trio} {moves pre part post : List (Tree 3)}

def FullAt (xs : List Trio) (i : Nat) (x : Trio) : Prop :=
  ∃ y, xs[i]? = some y ∧ Both y x ∧ cost x = Trio.initial+i

private theorem locate (p : Payload w) (h : moves = pre ++ (part ++ post))
    (size : pre.length = 844424930131971)
    (links : List.Forall₂ (fun z U => Same (image d a w z) U) xs part)
    (pos : FullAt xs i x) : Located moves d a w i x := by
  obtain ⟨_,j,e,t⟩ := pos
  exact position p h size links j e t

theorem threeEleven (o : TrioNext.Opt Trio.initial TrioMore.Three xs) :
    ∃ (b : Bool) (V : Tree 1),
      Big (leaves-1) V ∧ Free (leaves-2) V ∧ V.n = 281474976710660 ∧
      FullAt xs 0 StarChoice.candidate ∧
      FullAt xs 1 (TwoRows.row false) ∧
      FullAt xs 2 (JointForce.thirdRow (leaves-1) false) ∧
      FullAt xs 3 (term (leaves-1) (double (leaves-1))) ∧
      FullAt xs 4 (term (leaves-1) (FiveRows.side (leaves-1))) ∧
      FullAt xs 5 (term (leaves-1) (label (leaves-1) (!b) 3)) ∧
      FullAt xs 6 (term (leaves-1) (label (leaves-1) b 4)) ∧
      FullAt xs 7 (eighth (leaves-2) b) ∧
      FullAt xs 8 (ninth (leaves-2) b) ∧
      FullAt xs 9 (tenth (leaves-2) b) ∧
      FullAt xs 10 (eleventh (leaves-2) b V) := by
  have ht : 42 ≤ Trio.initial := by decide
  have long := BinaryDelay.length ht o
  obtain ⟨x,y,ys,rfl⟩ : ∃ x y ys, xs = x::y::ys := by
    match xs with
    | [] => rw [List.length_nil] at long; omega
    | [_] => rw [List.length_cons,List.length_nil] at long; omega
    | x::y::ys => exact ⟨x,y,ys,rfl⟩
  obtain ⟨b,z,u,v,g,j,q,r,a,c,tail,V,rfl,h₆,h₇,h₈,h₉,h₁₀,h₁₁,t,f,sz⟩ :=
    six (n:=leaves-2) rfl o
  have three : Both z (JointForce.thirdRow (leaves-1) false) := DoubleStar.third rfl o
  have four' := UpperSteps.fourth (k:=leaves-1) rfl o
  have five := SideSteps.fifth (k:=leaves-1) rfl o
  exact ⟨b,V,t,f,sz,
    ⟨x,rfl,StarOpening.first o,StarChoice.candidateCost⟩,
    ⟨y,rfl,JointForce.second o,TwoRows.rowCost false⟩,
    ⟨z,rfl,three,JointForce.thirdCost rfl false⟩,
    ⟨u,rfl,four',UpperSteps.fourthCost rfl⟩,
    ⟨v,rfl,five,SideSteps.fifthCost rfl⟩,
    ⟨g,rfl,h₆,SingleSide.pairCost rfl _ (by decide)⟩,
    ⟨j,rfl,h₇,SingleSide.pairCost rfl _ (by decide)⟩,
    ⟨q,rfl,h₈,Inside.eighthSize rfl _⟩,
    ⟨r,rfl,h₉,ninthSize rfl _⟩,
    ⟨a,rfl,h₁₀,tenthSize rfl _⟩,
    ⟨c,rfl,h₁₁,eleventhSize rfl _ sz⟩⟩

theorem allEleven (legal : TreeLegal 1 moves) (opt : moves.length = TREE 3) :
    ∃ (d : Fin 3) (a : Fin 2) (w : Bi) (b : Bool) (V : Tree 1), Payload w ∧
      Big (leaves-1) V ∧ Free (leaves-2) V ∧ V.n = 281474976710660 ∧
      Located moves d a w 0 StarChoice.candidate ∧
      Located moves d a w 1 (TwoRows.row false) ∧
      Located moves d a w 2 (JointForce.thirdRow (leaves-1) false) ∧
      Located moves d a w 3 (term (leaves-1) (double (leaves-1))) ∧
      Located moves d a w 4 (term (leaves-1) (FiveRows.side (leaves-1))) ∧
      Located moves d a w 5 (term (leaves-1) (label (leaves-1) (!b) 3)) ∧
      Located moves d a w 6 (term (leaves-1) (label (leaves-1) b 4)) ∧
      Located moves d a w 7 (eighth (leaves-2) b) ∧
      Located moves d a w 8 (ninth (leaves-2) b) ∧
      Located moves d a w 9 (tenth (leaves-2) b) ∧
      Located moves d a w 10 (eleventh (leaves-2) b V) := by
  obtain ⟨x,xs,play,ok,len,d,a,w,p,pre,T,ts,post,e,size,links,_,_⟩ :=
    StarBridge.block legal opt
  obtain ⟨b,V,t,f,sz,q₁,q₂,q₃,q₄,q₅,q₆,q₇,q₈,q₉,q₁₀,q₁₁⟩ :=
    threeEleven (TrioNext.ofMaximum (TrioMore.tripleSpec _) play ok len)
  exact ⟨d,a,w,b,V,p,t,f,sz,
    locate p e size links q₁,locate p e size links q₂,
    locate p e size links q₃,locate p e size links q₄,
    locate p e size links q₅,locate p e size links q₆,
    locate p e size links q₇,locate p e size links q₈,
    locate p e size links q₉,locate p e size links q₁₀,
    locate p e size links q₁₁⟩

theorem uppercaseNext (legal : TreeLegal 1 moves) (opt : moves.length = TREE 3) :
    ∃ (d : Fin 3) (a : Fin 2) (w : Bi) (b : Bool) (V : Tree 1) (X Y : Tree 3),
      Payload w ∧ Big (leaves-1) V ∧ Free (leaves-2) V ∧ V.n = 281474976710660 ∧
      moves[844424930131980]? = some X ∧ X.n = 844424930131981 ∧
      Same (image d a w (tenth (leaves-2) b)) X ∧
      moves[844424930131981]? = some Y ∧ Y.n = 844424930131982 ∧
      Same (image d a w (eleventh (leaves-2) b V)) Y := by
  obtain ⟨d,a,w,b,V,p,t,f,z,_,_,_,_,_,_,_,_,_,⟨X,i,h,r⟩,Y,j,k,l⟩ := allEleven legal opt
  exact ⟨d,a,w,b,V,X,Y,p,t,f,z,i,h,r,j,k,l⟩

#print axioms threeEleven
#print axioms allEleven
#print axioms uppercaseNext
end TreeThree.AfterSpike
end
