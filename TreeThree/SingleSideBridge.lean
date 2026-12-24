import TreeThree.SingleSideRows
import TreeThree.SideStepsBridge

/-! The first seven triples in a common colour frame. -/
noncomputable section
namespace TreeThree.SingleSide
open TreeResearch
open SideSteps (fifth fifthCost)
open UpperSteps (fourth fourthCost double term)
open StarWarm (leaves)
open GlobalExchange FundingShapes
open FriedmanOrderBridge (TREE)
open StarBridge (Same image imageOrder)
open StarChoice (candidate)
open Shift (Payload)
open JointForce (thirdRow thirdCost second)
open QuadPhase (Trio Match)
open TrioMore (Three)

private theorem transfer {d : Fin 3} {a : Fin 2} {w : Bi} {x y : Trio} {T : Tree 3}
    (p : Payload w) (both : MixOrder.Both x y) (h : Same (image d a w x) T) :
    Same (image d a w y) T :=
  ⟨ProfileTrees.law.trans ((imageOrder d a p).mpr both.2) h.1,
    ProfileTrees.law.trans h.2 ((imageOrder d a p).mpr both.1)⟩

theorem pairCost {k} (eq : k = leaves-1) (b : Bool) {i : Nat} (h : 1 ≤ i) :
    QuadPhase.cost (term k (label k b i)) = Trio.initial+2+i := by
  rw [term,UnaryWarm.cost3,UnaryWarm.jSize,price k b i h]
  have : Trio.initial = 3*k+8 := by subst k; decide
  omega

theorem uppercase {moves : List (Tree 3)} (legal : TreeLegal 1 moves)
    (opt : moves.length = TREE 3) :
    ∃ (d : Fin 3) (a : Fin 2) (w : Bi) (b : Bool) (T U V W X Y Z : Tree 3), Payload w ∧
      moves[844424930131971]? = some T ∧ Same (image d a w candidate) T ∧
      moves[844424930131972]? = some U ∧ U.n = 844424930131973 ∧
      Same (image d a w (TwoRows.row false)) U ∧
      moves[844424930131973]? = some V ∧ V.n = 844424930131974 ∧
      Same (image d a w (thirdRow (leaves-1) false)) V ∧
      moves[844424930131974]? = some W ∧ W.n = 844424930131975 ∧
      Same (image d a w (term (leaves-1) (double (leaves-1)))) W ∧
      moves[844424930131975]? = some X ∧ X.n = 844424930131976 ∧
      Same (image d a w (term (leaves-1) (FiveRows.side (leaves-1)))) X ∧
      moves[844424930131976]? = some Y ∧ Y.n = 844424930131977 ∧
      Same (image d a w (term (leaves-1) (label (leaves-1) (!b) 3))) Y ∧
      moves[844424930131977]? = some Z ∧ Z.n = 844424930131978 ∧
      Same (image d a w (term (leaves-1) (label (leaves-1) b 4))) Z := by
  obtain ⟨x,xs,play,ok,len,d,a,w,p,pre,T,ts,post,e,size,links,pos,h⟩ :=
    StarBridge.block legal opt
  have o := TrioNext.ofMaximum (TrioMore.tripleSpec _) play ok len
  have one := transfer p (StarOpening.first o) h
  have ht : 42 ≤ Trio.initial := by decide
  have reach := BinaryDelay.reach ht
  have long := BinaryDelay.length ht o
  match xs with
  | [] => rw [List.length_cons,List.length_nil] at long; omega
  | [_] => rw [List.length_cons,List.length_cons,List.length_nil] at long; omega
  | [_,_] => simp only [List.length_cons,List.length_nil] at long; omega
  | [_,_,_] => simp only [List.length_cons,List.length_nil] at long; omega
  | [_,_,_,_] => simp only [List.length_cons,List.length_nil] at long; omega
  | [_,_,_,_,_] => simp only [List.length_cons,List.length_nil] at long; omega
  | y::z::q::v::r::u::ys =>
    obtain ⟨b,sixth,seventh⟩ := sixthSeventh (k:=leaves-1) rfl o
    have both : MixOrder.Both z (thirdRow (leaves-1) false) := DoubleStar.third rfl o
    have forced := fourth (k:=leaves-1) rfl o
    have fifthShape := fifth (k:=leaves-1) rfl o
    cases links with
    | cons _ tail =>
      cases tail with
      | @cons _ U _ rest hu last =>
        cases last with
        | @cons _ V _ _ hv last' =>
          cases last' with
          | @cons _ W _ _ hw last'' =>
            cases last'' with
            | @cons _ X _ _ hx rem =>
              cases rem with
              | @cons _ Y _ _ hy rem' =>
                cases rem' with
                | @cons _ Z _ _ hz _ =>
                  have six := transfer p sixth hy
                  have seven := transfer p seventh hz
                  have ysz : Y.n = (image d a w (term (leaves-1) (label (leaves-1) (!b) 3))).n :=
                    le_antisymm (ProfileTrees.mono six.2) (ProfileTrees.mono six.1)
                  have zsz : Z.n = (image d a w (term (leaves-1) (label (leaves-1) b 4))).n :=
                    le_antisymm (ProfileTrees.mono seven.2) (ProfileTrees.mono seven.1)
                  rw [StarBridge.imageSize _ _ p,pairCost rfl _ (by decide)] at ysz
                  rw [StarBridge.imageSize _ _ p,pairCost rfl _ (by decide)] at zsz
                  have five := transfer p fifthShape hx
                  have xsz : X.n = (image d a w (term (leaves-1) (FiveRows.side (leaves-1)))).n :=
                    le_antisymm (ProfileTrees.mono five.2) (ProfileTrees.mono five.1)
                  rw [StarBridge.imageSize _ _ p,fifthCost rfl] at xsz
                  have four := transfer p forced hw
                  have sz : W.n = (image d a w (term (leaves-1) (double (leaves-1)))).n :=
                    le_antisymm (ProfileTrees.mono four.2) (ProfileTrees.mono four.1)
                  rw [StarBridge.imageSize _ _ p,fourthCost rfl] at sz
                  have two := transfer p (second o) hu
                  have three := transfer p both hv
                  have u : U.n = (image d a w (TwoRows.row false)).n :=
                    le_antisymm (ProfileTrees.mono two.2) (ProfileTrees.mono two.1)
                  have v : V.n = (image d a w (thirdRow (leaves-1) false)).n :=
                    le_antisymm (ProfileTrees.mono three.2) (ProfileTrees.mono three.1)
                  rw [StarBridge.imageSize _ _ p,TwoRows.rowCost] at u
                  rw [StarBridge.imageSize _ _ p,thirdCost rfl] at v
                  refine ⟨d,a,w,b,T,U,V,W,X,Y,Z,p,pos,one,?_,u,two,?_,v,three,?_,sz,four,?_,xsz,five,
                    ?_,ysz,six,?_,zsz,seven⟩ <;>
                    rw [e,List.getElem?_append_right (by omega),size] <;> rfl

#print axioms pairCost
#print axioms uppercase
end TreeThree.SingleSide
end
