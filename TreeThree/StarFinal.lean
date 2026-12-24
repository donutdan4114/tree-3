import TreeThree.StarBridge
import TreeThree.StarOpening

/-! The tree on turn 844424930131972 in every longest uppercase
game, with its colour choice and four-vertex side branch left free. -/
noncomputable section
namespace TreeThree.StarOpening
open TreeResearch GlobalExchange FundingShapes
open FriedmanOrderBridge (TREE)
open StarBridge (Same image imageOrder)
open StarChoice (candidate)
open Shift (Payload)
open QuadPhase (Match)
open TrioMore (Three)

theorem uppercase {moves : List (Tree 3)} (legal : TreeLegal 1 moves)
    (opt : moves.length = TREE 3) :
    ∃ (d : Fin 3) (a : Fin 2) (w : Bi) (T : Tree 3), Payload w ∧
      moves[844424930131971]? = some T ∧ T.n = 844424930131972 ∧
      Same (image d a w (OpeningSix.stars 281474976710655 281474976710654)) T := by
  obtain ⟨z,xs,play,ok,len,d,a,w,p,_,T,_,_,_,_,_,ix,h⟩ := StarBridge.block legal opt
  have o := TrioNext.ofMaximum (TrioMore.tripleSpec _) play ok len
  have head := first o
  have e : Same (image d a w candidate) T :=
    ⟨ProfileTrees.law.trans ((imageOrder d a p).mpr head.2) h.1,
     ProfileTrees.law.trans h.2 ((imageOrder d a p).mpr head.1)⟩
  have size : T.n = (image d a w candidate).n :=
    le_antisymm (ProfileTrees.mono e.2) (ProfileTrees.mono e.1)
  rw [StarBridge.imageSize _ _ p,StarChoice.candidateCost] at size
  exact ⟨d,a,w,T,p,ix,size,e⟩

#print axioms uppercase
end TreeThree.StarOpening
end
