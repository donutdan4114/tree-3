import TreeThree.DTransfer
import TreeThree.DBin
import TreeThree.DSib
import TreeThree.DFourStrict
import TreeThree.DUnique

/-! An exact two-way fourth-move comparison. -/
namespace TreeThree.DTwo
open TreeResearch GlobalExchange Small Opening OpeningLift DGoal
open DFour (residual Wins nextAt)
open MultiOrder (W)
open FriedmanOrderBridge (TREE)

theorem gap {p : Bi} (m : p ∈ DFour.menu) :
    p = F ∨ p = L ∨ 126 + 22 * residual p ≤ residual F := by
  rcases DGoal.partition.mp m with rfl|rfl|rfl|s|k
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr shortBound)
  · exact .inr (.inr (DGoal.transfer (DSib.works s)))
  exact .inr (.inr (DGoal.transfer (DBin.works k)))

theorem winner {p : Bi} (m : p ∈ DFour.menu) (opt : Wins p) : p = F ∨ p = L := by
  rcases gap m with f|l|h
  · exact .inl f
  · exact .inr l
  have := (DFour.best_iff m).mp opt F memberF
  omega

theorem colour : W 0 = 5 + max (residual F) (residual L) := by
  obtain ⟨p,m,opt⟩ := DFour.someWinner
  have f := (DFour.best_iff m).mp opt F memberF
  have l := (DFour.best_iff m).mp opt L memberL
  unfold Wins at opt
  rcases winner m opt with rfl|rfl <;> omega

theorem F_wins : Wins F ↔ residual L ≤ residual F := by rw [Wins,colour]; omega

theorem L_wins : Wins L ↔ residual F ≤ residual L := by rw [Wins,colour]; omega

theorem joint :
    ∃ p, (p = F ∨ p = L) ∧ W 0 = 5 + residual p ∧
    BinarySplit.v 0 = 5 + nextAt (wide 0) p ∧
    TREEn.u 0 = 5 + nextAt (Front.allow 0) p ∧
    TREEn.w 0 = 5 + nextAt (Collapse.external 0) p ∧
    TREE 3 = 4 + nextAt anyTree p := by
  obtain ⟨p,m,w,e⟩ := DFour.joint
  exact ⟨p,winner m w,w,e⟩

theorem tree : TREE 3 = 4 + max (nextAt anyTree F) (nextAt anyTree L) := by
  have f := DFour.capAt (A:=anyTree) memberF (fun _ _ => trivial)
  have l := DFour.capAt (A:=anyTree) memberL (fun _ _ => trivial)
  have d := OpeningOne.tree
  obtain ⟨p,h,_,_,_,_,v⟩ := joint
  rcases h with rfl|rfl <;> omega

#print axioms gap
#print axioms winner
#print axioms joint
#print axioms tree
end TreeThree.DTwo
