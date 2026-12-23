import TreeThree.GuardCompare

/-! Compatibility with the existing opening and a fresh unguarded tail. -/
namespace TreeThree.Guard
open NativeBranches FundingShapes GoucherShape GoucherReflect GoucherSize Band
open NativeComb (Mono)

variable {u : Tag} {S T U : Bi} {a b : Nat} {X : Mono}

theorem Code.noOrdinary (s : Code u S T) (h : Line U) : ¬ Enters T U := by
  induction s with
  | step _ _ _ ih => exact fun cmp => ih (drop cmp)
  | @bottom j Y pos =>
    induction h with
    | bottom =>
      intro cmp
      rcases (constructorLaw ..).mp cmp with ⟨_,f,_,hit⟩|⟨i,dive⟩
      · let z : Fin u.k := ⟨0,by have := u.two; omega⟩
        have e := hit (Fin.natAdd (0+j+1) z)
        rw [right] at e
        exact noArm _ _ e
      · exact noBodyDive pos i (trans (baseIn _ _ _) dive)
    | step _ _ _ ih =>
      intro cmp
      rcases (constructorLaw ..).mp cmp with ⟨_,f,fi,hit⟩|⟨i,dive⟩
      · exact noBottomPair f fi hit
      · exact ih (forceGreen (by omega) dive).2

theorem Code.mark (s : Code u S T) : FundingTail.hasB (real T) := by
  obtain ⟨i,hi⟩ := s.source.mark
  obtain ⟨e⟩ := (NativeBranches.exact ..).mp s.lift
  exact ⟨e.f i,(e.label i).trans hi⟩

private theorem blueRoot (h : T ∈ Spine.firstSix) :
    ∃ p, ∃ F : Fin p → Bi, T = graft B F ∧ 0 < p := by
  simp [Spine.firstSix,pre] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,_,rfl,by decide⟩
  · exact ⟨2,_,rfl,by decide⟩
  all_goals exact ⟨1,_,rfl,by decide⟩

theorem Code.avoidSix (s : Code u S T) (mem : U ∈ Spine.firstSix) : ¬ Enters U T := by
  obtain ⟨p,F,rfl,pos⟩ := blueRoot mem
  have avoid : ¬ Enters (graft B F) long := by
    intro hit
    apply GoucherPre.avoidBody (a:=1) (b:=0) (X:=NativeComb.leaf) (Spine.sixMem mem)
    exact (constructorLaw ..).mpr (Or.inr ⟨0, hit⟩)
  induction s with
  | @bottom j X =>
    intro cmp
    rcases (constructorLaw ..).mp cmp with ⟨eq,_⟩|⟨i,dive⟩
    · contradiction
    cases i using Fin.addCases with
    | left i =>
      rw [left] at dive
      apply GoucherPre.avoidBody (a:=0) (b:=j) (X:=X) (Spine.sixMem mem)
      exact (constructorLaw ..).mpr (.inr ⟨i,dive⟩)
    | right i =>
      rw [right] at dive
      exact noBlue pos _ dive
  | step _ _ _ ih =>
    intro cmp
    rcases (constructorLaw ..).mp cmp with ⟨eq,_⟩ | ⟨i,dive⟩
    · contradiction
    exact ih (onlyLast avoid (noLeaf pos) dive).2

theorem Code.avoidSplit (s : Code u S T) (pos : 0 < a+b) :
    ¬ Enters (Spine.splitTree a b X) T := by
  induction s with
  | @bottom j Y =>
    have blocked (i) : ¬ Enters (body a b X) (extend u (kids 0 j Y) i) := by
      cases i using Fin.addCases with
      | left i => rw [left]; exact noBodyDive pos i
      | right i => rw [right]; exact noFork (by omega) _
    let ks (i : Fin 2) := if i.val=0 then body a b X else Spine.guardArm
    intro cmp
    rcases (constructorLaw C C ks _).mp cmp with ⟨_,f,_,hit⟩ | ⟨i,dive⟩
    · exact blocked (f 0) (hit 0)
    · exact blocked i (branch (t:=C) (k:=ks) 0 dive)
  | @step _ T p q _ ih =>
    intro cmp
    rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,hit⟩ | ⟨i,dive⟩
    · have x : Enters (body a b X) (arms p q T (f 0)) := hit 0
      have y : Enters Spine.guardArm (arms p q T (f 1)) := hit 1
      have eq := (forceGreen (Nat.succ_pos _) x).1.trans (forceGreen (Nat.succ_pos _) y).1.symm
      exact (by decide : (0 : Fin 2) ≠ 1) (inj 0 1 (Fin.ext eq))
    · exact ih (forceGreen (Nat.succ_pos _) dive).2

#print axioms Code.noOrdinary
#print axioms Code.avoidSix
#print axioms Code.avoidSplit
end TreeThree.Guard
