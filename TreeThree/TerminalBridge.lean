import TreeThree.TerminalBridgeFixed

/-! Carry the first fifteen positions into a single colour frame.
The fifteenth active pair contains the ternary marker and a one-vertex
extension of the thirteenth partner avoiding the eleventh partner. -/
noncomputable section
namespace TreeThree.AfterSpike
open TreeResearch GlobalExchange FundingShapes
open QuadPhase (Trio)
open ProfileTrees (E)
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

private theorem locateTerminal (p : Payload w) (h : moves = pre ++ (part ++ post))
    (size : pre.length = 844424930131971)
    (links : List.Forall₂ (fun z U => Same (image d a w z) U) xs part)
    (pos : FullAt xs i x) : Located moves d a w i x := by
  obtain ⟨_,j,e,t⟩ := pos
  exact position p h size links j e t

theorem threeFifteen (o : TrioNext.Opt Trio.initial TrioMore.Three xs) :
    ∃ (b : Bool) (A T L : Tree 1),
      Big (leaves-1) A ∧ Free (leaves-2) A ∧ A.n = 281474976710660 ∧
      Big (leaves-1) T ∧ Free (leaves-2) T ∧ ¬ E A T ∧ T.n = 281474976710662 ∧
      Cover (leaves-2) A T L ∧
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
      FullAt xs 10 (eleventh (leaves-2) b A) ∧
      FullAt xs 11 (twelfth (leaves-2) b A) ∧
      FullAt xs 12 (thirteenth (leaves-2) b T) ∧
      FullAt xs 13 (fourteenth (leaves-2) b A) ∧
      FullAt xs 14 (fifteenth (leaves-2) b L) := by
  have ht : 42 ≤ Trio.initial := by decide
  have long := BinaryDelay.length ht o
  obtain ⟨x,y,ys,rfl⟩ : ∃ x y ys, xs = x::y::ys := by
    match xs with
    | [] => rw [List.length_nil] at long; omega
    | [_] => rw [List.length_cons,List.length_nil] at long; omega
    | x::y::ys => exact ⟨x,y,ys,rfl⟩
  obtain ⟨b,z,u,v,g,j,q,r,a,c,i,k,mv,ll,tail,A,T,L,rfl,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅,aa,af,an,t,tf,m,tn,cov⟩ :=
    terminalTen (n:=leaves-2) rfl o
  have three : MixOrder.Both z (JointForce.thirdRow (leaves-1) false) := DoubleStar.third rfl o
  have four' := UpperSteps.fourth (k:=leaves-1) rfl o
  have five := SideSteps.fifth (k:=leaves-1) rfl o
  exact ⟨b,A,T,L,aa,af,an,t,tf,m,tn,cov,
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
    ⟨c,rfl,h₁₁,eleventhSize rfl _ an⟩,
    ⟨i,rfl,h₁₂,twelfthSize rfl _ an⟩,
    ⟨k,rfl,h₁₃,thirteenthSize rfl _ tn⟩,
    ⟨mv,rfl,h₁₄,fourteenthSize rfl _ an⟩,
    ⟨ll,rfl,h₁₅,fifteenthSize rfl _ cov.2.2.2.2⟩⟩

theorem allFifteen (legal : TreeLegal 1 moves) (opt : moves.length = TREE 3) :
    ∃ (d : Fin 3) (a : Fin 2) (w : Bi) (b : Bool) (A T L : Tree 1), Payload w ∧
      Big (leaves-1) A ∧ Free (leaves-2) A ∧ A.n = 281474976710660 ∧
      Big (leaves-1) T ∧ Free (leaves-2) T ∧ ¬ E A T ∧ T.n = 281474976710662 ∧
      Cover (leaves-2) A T L ∧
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
      Located moves d a w 10 (eleventh (leaves-2) b A) ∧
      Located moves d a w 11 (twelfth (leaves-2) b A) ∧
      Located moves d a w 12 (thirteenth (leaves-2) b T) ∧
      Located moves d a w 13 (fourteenth (leaves-2) b A) ∧
      Located moves d a w 14 (fifteenth (leaves-2) b L) := by
  obtain ⟨x,xs,play,ok,len,d,a,w,p,pre,U,ts,post,e,size,links,_,_⟩ :=
    StarBridge.block legal opt
  obtain ⟨b,A,T,L,aa,af,an,t,tf,m,tn,cov,q₁,q₂,q₃,q₄,q₅,q₆,q₇,q₈,q₉,q₁₀,q₁₁,q₁₂,q₁₃,q₁₄,q₁₅⟩ :=
    threeFifteen (TrioNext.ofMaximum (TrioMore.tripleSpec _) play ok len)
  exact ⟨d,a,w,b,A,T,L,p,aa,af,an,t,tf,m,tn,cov,
    locateTerminal p e size links q₁,locateTerminal p e size links q₂,
    locateTerminal p e size links q₃,locateTerminal p e size links q₄,
    locateTerminal p e size links q₅,locateTerminal p e size links q₆,
    locateTerminal p e size links q₇,locateTerminal p e size links q₈,
    locateTerminal p e size links q₉,locateTerminal p e size links q₁₀,
    locateTerminal p e size links q₁₁,locateTerminal p e size links q₁₂,
    locateTerminal p e size links q₁₃,locateTerminal p e size links q₁₄,
    locateTerminal p e size links q₁₅⟩

theorem uppercaseTerminal (legal : TreeLegal 1 moves) (opt : moves.length = TREE 3) :
    ∃ (d : Fin 3) (a : Fin 2) (w : Bi) (b : Bool) (A T L : Tree 1) (X Y Z R S : Tree 3),
      Payload w ∧ Big (leaves-1) A ∧ Free (leaves-2) A ∧ A.n = 281474976710660 ∧
      Big (leaves-1) T ∧ Free (leaves-2) T ∧ ¬ E A T ∧ T.n = 281474976710662 ∧
      Big (leaves-1) L ∧ Free (leaves-2) L ∧ ¬ E A L ∧ E T L ∧ L.n = 281474976710663 ∧
      moves[844424930131981]? = some X ∧ X.n = 844424930131982 ∧
      Same (image d a w (eleventh (leaves-2) b A)) X ∧
      moves[844424930131982]? = some Y ∧ Y.n = 844424930131983 ∧
      Same (image d a w (twelfth (leaves-2) b A)) Y ∧
      moves[844424930131983]? = some Z ∧ Z.n = 844424930131984 ∧
      Same (image d a w (thirteenth (leaves-2) b T)) Z ∧
      moves[844424930131984]? = some R ∧ R.n = 844424930131985 ∧
      Same (image d a w (fourteenth (leaves-2) b A)) R ∧
      moves[844424930131985]? = some S ∧ S.n = 844424930131986 ∧
      Same (image d a w (fifteenth (leaves-2) b L)) S := by
  obtain ⟨d,a,w,b,A,T,L,p,aa,af,an,t,tf,m,tn,⟨l',lf,lm,lt,ln⟩,_,_,_,_,_,_,_,_,_,_,
    ⟨X,i,h,r⟩,⟨Y,j,k,l⟩,⟨Z,g,u,c⟩,⟨R,f,o,h'⟩,S,g',s',e'⟩ := allFifteen legal opt
  exact ⟨d,a,w,b,A,T,L,X,Y,Z,R,S,p,aa,af,an,t,tf,m,tn,l',lf,lm,lt,ln,
    i,h,r,j,k,l,g,u,c,f,o,h',g',s',e'⟩

#print axioms threeFifteen
#print axioms allFifteen
#print axioms uppercaseTerminal
end TreeThree.AfterSpike
end
