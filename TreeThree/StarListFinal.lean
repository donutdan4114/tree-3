import TreeThree.StarList
import TreeThree.StarFinal

/-! Two successive turns in every longest three-colour history.
The same frame and choices of colours apply to both. -/
noncomputable section
namespace TreeThree.StarList
open TreeResearch GlobalExchange FundingShapes
open FriedmanOrderBridge (TREE)
open StarBridge (Same image imageOrder)
open StarChoice (candidate)
open Shift (Payload)
open QuadPhase (Trio Match)
open TrioMore (Three)

private theorem transfer {d : Fin 3} {a : Fin 2} {w : Bi} {x y : Trio} {T : Tree 3}
    (p : Payload w) (both : MixOrder.Both x y) (h : Same (image d a w x) T) :
    Same (image d a w y) T :=
  ⟨ProfileTrees.law.trans ((imageOrder d a p).mpr both.2) h.1,
    ProfileTrees.law.trans h.2 ((imageOrder d a p).mpr both.1)⟩

theorem uppercase {moves : List (Tree 3)} (legal : TreeLegal 1 moves)
    (opt : moves.length = TREE 3) :
    ∃ (d : Fin 3) (a : Fin 2) (w : Bi) (T U : Tree 3) (r : Index), Payload w ∧
      moves[844424930131971]? = some T ∧ Same (image d a w candidate) T ∧
      moves[844424930131972]? = some U ∧ U.n = 844424930131973 ∧
      Same (image d a w (row r)) U := by
  obtain ⟨z,xs,play,ok,len,d,a,w,p,pre,T,ts,post,e,size,links,pos,h⟩ :=
    StarBridge.block legal opt
  have o := TrioNext.ofMaximum (TrioMore.tripleSpec _) play ok len
  have first := transfer p (StarOpening.first o) h
  cases xs with
  | nil =>
    have ht : 42 ≤ Trio.initial := by decide
    have := BinaryDelay.reach ht
    have := BinaryDelay.length ht o
    rw [List.length_cons,List.length_nil] at this
    omega
  | cons x xs =>
    obtain ⟨r,both⟩ := second o
    cases links with
    | cons _ tail =>
      cases tail with
      | @cons _ U _ rest hu _ =>
        have g := transfer p both hu
        have n : U.n = (image d a w (row r)).n :=
          le_antisymm (ProfileTrees.mono g.2) (ProfileTrees.mono g.1)
        rw [StarBridge.imageSize _ _ p,rowCost] at n
        refine ⟨d,a,w,T,U,r,p,pos,first,?_,n,g⟩
        rw [e,List.getElem?_append_right (by omega),size]
        rfl

#print axioms uppercase
end TreeThree.StarList
end
