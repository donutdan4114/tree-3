import TreeThree.FanGuardCore

/-! Every old Guard play belongs to level one. Arbitrary higher levels
remain compatible with the same split opening. -/
namespace TreeThree.FanGuard
open NativeBranches FundingShapes GoucherShape GoucherReflect GoucherSize Band
open Guard (Tag refl trans forceGreen onlyLast)
open NativeComb (Mono)

variable {w j a b : Nat} {S T U : Bi} {X : Mono} {u : Tag}

private theorem oldTip (i : Fin (0+j+1)) : Tip w (kids 0 j X i) := by
  rw [kids,if_neg (by omega)]
  split
  · exact .blue
  exact .pure X

theorem fromLine (h : Line S) : Limit w S := by
  induction h with
  | bottom pos => exact .bottom ⟨⟨_,_,pos,refl _⟩,oldTip⟩
  | step a m _ ih => exact .step a m ih

theorem fromCode (h : Guard.Code u S T) : Limit (w+1) T := by
  induction h with
  | @bottom j Y pos =>
    refine .bottom ⟨⟨j,Y,pos,Guard.baseIn u j Y⟩,?_⟩
    intro i
    cases i using Fin.addCases with
    | left i => rw [Guard.left]; exact oldTip _
    | right i => rw [Guard.right,narrow]; exact .guarded _ _ (by omega)
  | step a m _ ih => exact .step a m ih

theorem fromSafe (h : Guard.Safe T) : Limit (w+1) T := by
  rcases h with ⟨_,_,_,c⟩|s
  · exact fromCode c
  exact fromLine s

theorem Limit.raise (h : Limit w T) : Limit (w+1) T := by
  induction h with
  | bottom ok => exact .bottom ⟨ok.1,fun i => (ok.2 i).raise⟩
  | step a m _ ih => exact .step a m ih

private theorem blueRoot (h : T ∈ Spine.firstSix) :
    ∃ p, ∃ F : Fin p → Bi, T = graft B F ∧ 0 < p := by
  simp [Spine.firstSix,pre] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,_,rfl,by decide⟩
  · exact ⟨2,_,rfl,by decide⟩
  all_goals exact ⟨1,_,rfl,by decide⟩

theorem Limit.six (s : Limit w T) (mem : U ∈ Spine.firstSix) : ¬ Enters U T := by
  obtain ⟨p,F,rfl,pos⟩ := blueRoot mem
  have avoid : ¬ Enters (graft B F) long := by
    intro hit
    apply GoucherPre.avoidBody (a:=1) (b:=0) (X:=NativeComb.leaf) (Spine.sixMem mem)
    exact (constructorLaw ..).mpr (Or.inr ⟨0, hit⟩)
  induction s with
  | bottom ok =>
    intro cmp
    rcases (constructorLaw ..).mp cmp with ⟨eq,_⟩|⟨i,dive⟩
    · contradiction
    exact (ok.2 i).noBlue pos dive
  | step _ _ _ ih =>
    intro cmp
    rcases (constructorLaw ..).mp cmp with ⟨eq,_⟩ | ⟨i,dive⟩
    · contradiction
    exact ih (onlyLast avoid (noLeaf pos) dive).2

theorem Limit.split (s : Limit w T) (pos : 0 < a+b) :
    ¬ Enters (Spine.splitTree a b X) T := by
  induction s with
  | bottom ok =>
    let ks (i : Fin 2) := if i.val=0 then body a b X else Spine.guardArm
    intro cmp
    rcases (constructorLaw C C ks _).mp cmp with ⟨_,f,_,hit⟩ | ⟨i,dive⟩
    · exact (ok.2 (f 0)).noBody (X:=X) pos (hit 0)
    · exact (ok.2 i).noBody (X:=X) pos (branch (t:=C) (k:=ks) 0 dive)
  | @step T p q _ ih =>
    intro cmp
    rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,hit⟩ | ⟨i,dive⟩
    · have x : Enters (body a b X) (arms p q T (f 0)) := hit 0
      have y : Enters Spine.guardArm (arms p q T (f 1)) := hit 1
      have eq := (forceGreen (Nat.succ_pos _) x).1.trans (forceGreen (Nat.succ_pos _) y).1.symm
      exact (by decide : (0 : Fin 2) ≠ 1) (inj 0 1 (Fin.ext eq))
    · exact ih (forceGreen (Nat.succ_pos _) dive).2

#print axioms fromSafe
#print axioms Limit.six
#print axioms Limit.split
end TreeThree.FanGuard
