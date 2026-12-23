import TreeThree.SegmentShape

/-! The six opening patterns and the split trees are excluded by every
segment. At a boundary, neither green arm of the split tree can enter
the long blue arm. -/
namespace TreeThree.Segment
open NativeBranches FundingShapes GoucherShape GoucherReflect GoucherSize
open NativeComb (Mono)
open Spine (arms row lastArm guardArm splitTree splitAvoidBody firstSix sixMem)

theorem Form.mark {r k : Nat} {S : Bi} (h : Form r k S) : FundingTail.hasB (real S) := by
  induction h with
  | bottom pos => exact bodyMark pos
  | step n _ ih =>
    apply viaChild _ _ (Fin.last n)
    rwa [lastArm]
  | boundary _ ih => exact viaChild _ _ (1 : Fin 2) ih

private theorem blueRoot {T : Bi} (h : T ∈ firstSix) :
    ∃ n, ∃ k : Fin n → Bi, T = graft B k ∧ 0 < n := by
  simp [firstSix,pre] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,_,rfl,by decide⟩
  · exact ⟨2,_,rfl,by decide⟩
  all_goals exact ⟨1,_,rfl,by decide⟩

theorem avoidSix {T S : Bi} {r k : Nat} (h : T ∈ Spine.firstSix) (hs : Form r k S) :
    ¬ Enters T S := by
  obtain ⟨p,F,rfl,pos⟩ := blueRoot h
  have avoid : ¬ Enters (graft B F) long := by
    intro hit
    apply GoucherPre.avoidBody (a:=1) (b:=0) (X:=NativeComb.leaf) (sixMem h)
    exact (constructorLaw ..).mpr (Or.inr ⟨0, hit⟩)
  induction hs with
  | bottom => exact GoucherPre.avoidBody (sixMem h)
  | step _ _ ih =>
    intro cmp
    rcases (constructorLaw ..).mp cmp with ⟨eq,_⟩ | ⟨i,dive⟩
    · contradiction
    rw [arms] at dive
    split at dive
    · exact noLeaf pos dive
    exact ih dive
  | @boundary r k S _ ih =>
    intro cmp
    rcases (constructorLaw ..).mp cmp with ⟨eq,_⟩ | ⟨i,dive⟩
    · contradiction
    change Enters _ (if i.val = 0 then long else S) at dive
    split at dive
    · exact avoid dive
    exact ih dive

private theorem noGreenLong {n : Nat} {F : Fin n → Bi} (pos : 0 < n) :
    ¬ Enters (graft C F) long := by
  intro cmp
  rcases (constructorLaw ..).mp cmp with ⟨eq,_⟩ | ⟨_,dive⟩
  · contradiction
  exact noLeaf pos dive

theorem avoidSplit {a b r k : Nat} {X : Mono} {T : Bi} (pos : 0 < a+b) (ht : Form r k T) :
    ¬ Enters (Spine.splitTree a b X) T := by
  induction ht with
  | bottom => exact splitAvoidBody pos
  | @step r k T n _ ih =>
    intro cmp
    rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,hit⟩ | ⟨i,dive⟩
    · have left : Enters (body a b X) (arms n T (f 0)) := hit 0
      have right : Enters guardArm (arms n T (f 1)) := hit 1
      rw [arms] at left right
      split at left
      · exact noLeaf (Nat.succ_pos _) left
      split at right
      · exact noLeaf (Nat.succ_pos _) right
      have eq : f 0 = f 1 := Fin.ext (by omega)
      exact (by decide : (0 : Fin 2) ≠ 1) (inj 0 1 eq)
    · rw [arms] at dive
      split at dive
      · exact noLeaf (Nat.succ_pos _) dive
      exact ih dive
  | @boundary r k T _ ih =>
    intro cmp
    rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,hit⟩ | ⟨i,dive⟩
    · have left : Enters (body a b X) (if (f 0).val = 0 then long else T) := hit 0
      have right : Enters guardArm (if (f 1).val = 0 then long else T) := hit 1
      split at left
      · exact noGreenLong (Nat.succ_pos _) left
      split at right
      · exact noGreenLong (Nat.succ_pos _) right
      have eq : f 0 = f 1 := Fin.ext (by omega)
      exact (by decide : (0 : Fin 2) ≠ 1) (inj 0 1 eq)
    · change Enters _ (if i.val = 0 then long else T) at dive
      split at dive
      · exact noGreenLong (Nat.succ_pos _) dive
      exact ih dive

#print axioms Form.mark
#print axioms avoidSix
#print axioms avoidSplit
end TreeThree.Segment
