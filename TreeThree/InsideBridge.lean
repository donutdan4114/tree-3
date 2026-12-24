import TreeThree.InsideFixed

noncomputable section
namespace TreeThree.Inside
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (node project align tip tipIn chain bush up upIn upSize edge)
open GuardPair (fork forkSize)
open StarWarm (B J graft arms leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open MixOrder (Both)
open PairStart (Big row)
open MiddleSingle (Large)
open StrictSeeds (spike form)
open CombLevels (Word tree)
variable {n d : Nat} {T V W U X Y : Tree 1} {x y : Trio}

open FundingShapes
open FriedmanOrderBridge (TREE)
open StarBridge (Same image imageOrder)
open Shift (Payload)
open UpperSteps (term)

private theorem transfer {d : Fin 3} {a : Fin 2} {w : Bi} {x y : Trio} {T : Tree 3}
    (p : Payload w) (both : MixOrder.Both x y) (h : Same (image d a w x) T) :
    Same (image d a w y) T :=
  ⟨ProfileTrees.law.trans ((imageOrder d a p).mpr both.2) h.1,
    ProfileTrees.law.trans h.2 ((imageOrder d a p).mpr both.1)⟩

theorem uppercase {moves : List (Tree 3)} (legal : TreeLegal 1 moves)
    (opt : moves.length = TREE 3) :
    ∃ (d : Fin 3) (a : Fin 2) (w : Bi) (b : Bool) (Y Z Q : Tree 3), Payload w ∧
      moves[844424930131976]? = some Y ∧
      Same (image d a w (term (leaves-1) (SingleSide.label (leaves-1) (!b) 3))) Y ∧
      moves[844424930131977]? = some Z ∧
      Same (image d a w (term (leaves-1) (SingleSide.label (leaves-1) b 4))) Z ∧
      moves[844424930131978]? = some Q ∧ Q.n = 844424930131979 ∧
      Same (image d a w (eighth (leaves-2) b)) Q := by
  obtain ⟨x,xs,play,ok,len,d,a,w,p,pre,T,ts,post,e,size,links,pos,h⟩ :=
    StarBridge.block legal opt
  have o := TrioNext.ofMaximum (TrioMore.tripleSpec _) play ok len
  have ht : 42 ≤ Trio.initial := by decide
  have reach := BinaryDelay.reach ht
  have long := BinaryDelay.length ht o
  cases xs with
  | nil => rw [List.length_cons,List.length_nil] at long; omega
  | cons y ys =>
    obtain ⟨b,z,u,v,g,j,q,tail,rfl,six,seven,eight⟩ := three (n:=leaves-2) rfl o
    cases links with
    | cons _ l =>
      cases l with
      | cons _ l =>
        cases l with
        | cons _ l =>
          cases l with
          | cons _ l =>
            cases l with
            | cons _ l =>
              cases l with
              | @cons _ Y _ _ hy l =>
                cases l with
                | @cons _ Z _ _ hz l =>
                  cases l with
                  | @cons _ Q _ _ hq _ =>
                    have y' := transfer p six hy
                    have z' := transfer p seven hz
                    have q' := transfer p eight hq
                    have sz : Q.n = (image d a w (eighth (leaves-2) b)).n :=
                      le_antisymm (ProfileTrees.mono q'.2) (ProfileTrees.mono q'.1)
                    rw [StarBridge.imageSize _ _ p,eighthSize (n:=leaves-2) rfl] at sz
                    refine ⟨d,a,w,b,Y,Z,Q,p,?_,y',?_,z',?_,sz,q'⟩ <;>
                      rw [e,List.getElem?_append_right (by omega),size] <;> rfl

#print axioms uppercase
end TreeThree.Inside
end
