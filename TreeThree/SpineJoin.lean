import TreeThree.SpineShape
import TreeThree.SpineFork

/-! Omit the last chain of the two-depth opening. A fork whose
two arms both need a green parent above blue cannot enter a spine.
The six remaining opening trees all have blue roots. -/
namespace TreeThree.Spine
open FundingShapes NativeBranches GoucherShape GoucherReflect
open NativeComb (Mono)

def firstSix : List Bi := pre.take 6

set_option maxHeartbeats 1000000 in
theorem sixLegal : TreeResearch.TreeLegal 2 (firstSix.map real) :=
  GoucherPre.checked (xs:=firstSix) (by decide +kernel)

theorem sixMem {T : Bi} (h : T ∈ firstSix) : T ∈ pre := List.mem_of_mem_take h

private theorem rootBlue {T : Bi} (h : T ∈ firstSix) :
    ∃ n, ∃ k : Fin n → Bi, T = graft B k ∧ 0 < n := by
  simp [firstSix,pre] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,_,rfl,by decide⟩
  · exact ⟨2,_,rfl,by decide⟩
  · exact ⟨1,_,rfl,by decide⟩
  · exact ⟨1,_,rfl,by decide⟩
  · exact ⟨1,_,rfl,by decide⟩
  · exact ⟨1,_,rfl,by decide⟩

theorem avoidSix {k : Nat} {T S : Bi} {d : Nat} (h : T ∈ firstSix) (hs : Shape k d S) :
    ¬ Enters T S := by
  induction hs with
  | bottom => exact GoucherPre.avoidBody (sixMem h)
  | @step d S n _ ih =>
    obtain ⟨p,k,rfl,pos⟩ := rootBlue h
    intro cmp
    rcases (constructorLaw ..).mp cmp with ⟨eq,_⟩ | ⟨i,dive⟩
    · contradiction
    rw [arms] at dive
    split at dive
    · exact noLeaf pos dive
    exact ih dive

theorem avoidSixSplit {T : Bi} {a b : Nat} {X : Mono} (h : T ∈ firstSix) :
    ¬ Enters T (splitTree a b X) := by
  obtain ⟨p,k,rfl,pos⟩ := rootBlue h
  intro cmp
  rcases (constructorLaw ..).mp cmp with ⟨eq,_⟩ | ⟨i,dive⟩
  · contradiction
  change Enters _ (if i.val=0 then body a b X else guardArm) at dive
  split at dive
  · exact GoucherPre.avoidBody (sixMem h) dive
  rcases (constructorLaw ..).mp dive with ⟨eq,_⟩ | ⟨_,sub⟩
  · contradiction
  exact noLeaf pos sub

theorem avoidSplit {a b d k : Nat} {X : Mono} {T : Bi} (pos : 0 < a+b) (ht : Shape k d T) :
    ¬ Enters (splitTree a b X) T := by
  induction ht with
  | bottom => exact splitAvoidBody pos
  | @step d T n _ ih =>
    intro cmp
    rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,hit⟩|⟨i,dive⟩
    · have left : Enters (body a b X) (arms n T (f 0)) := hit 0
      have right : Enters guardArm (arms n T (f 1)) := hit 1
      rw [arms] at left right
      split at left
      · exact noLeaf (Nat.succ_pos _) left
      split at right
      · exact noLeaf (Nat.succ_pos _) right
      have : f 0 = f 1 := Fin.ext (by omega)
      exact (by decide : (0 : Fin 2) ≠ 1) (inj 0 1 this)
    · rw [arms] at dive
      split at dive
      · exact noLeaf (Nat.succ_pos _) dive
      exact ih dive

#print axioms sixLegal
#print axioms avoidSix
#print axioms avoidSplit
end TreeThree.Spine
