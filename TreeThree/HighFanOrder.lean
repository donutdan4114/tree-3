import TreeThree.HighFanFrame

/-! The pair (height, multiplicity minus one) decreases strictly down
the line. At an equal pair, the available leaf count separates runs. -/
namespace TreeThree.HighFan
open NativeBranches FundingShapes GoucherShape GoucherSize GoucherReflect
open NativeComb (Mono)
open Guard (refl trans)
open FanGuard (fan arm Limit)

variable {a b d h j k l m n w : Nat} {X : Mono} {S T U : Bi}

theorem casesFrame (s : Holds S) (cmp : Enters (frame h k b S) (frame d m n T)) :
    (h≤d ∧ k≤m ∧ k+b≤m+n ∧ Enters S T) ∨ Enters (frame h k b S) T := by
  rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,hit⟩|⟨i,dive⟩
  · have e := hit (Fin.last (k+1+b))
    rw [last] at e
    obtain ⟨endpos,sub⟩ := terminal s.noArm s.noBlue e
    let idx (i : Fin (k+1)) : Fin (k+1+b+1) := ⟨i.val,by omega⟩
    have small (i : Fin (k+1)) : (f (idx i)).val < m+1 ∧ h ≤ d := by
      have lt : (idx i).val < k+1 := i.isLt
      have bound : (f (idx i)).val < m+1+n := by
        by_contra bad
        have eq := inj (idx i) (Fin.last (k+1+b)) (Fin.ext (by omega))
        rw [eq,Fin.val_last] at lt
        omega
      have t := hit (idx i)
      rw [arms,if_pos lt,arms,if_pos bound] at t
      split at t
      · exact ⟨by assumption,FanGuard.height t⟩
      obtain ⟨r,ks,pos,z⟩ := FanGuard.starts 0 h
      rw [z] at t
      exact (noLeaf pos t).elim
    have count := NativeChildren.finiteInjection f inj
    refine .inl ⟨(small 0).2,?_,by omega,sub⟩
    let g (i : Fin (k+1)) : Fin (m+1) := ⟨(f (idx i)).val,(small i).1⟩
    apply Nat.le_of_succ_le_succ
    apply NativeChildren.finiteInjection g
    intro i r p
    exact Fin.ext (congrArg (Fin.val (n:=k+1+b+1)) (inj (idx i) (idx r) (Fin.ext (congrArg (Fin.val (n:=m+1)) p))))
  exact .inr (terminal s.up.noArm s.up.noBlue dive).2

inductive Below : Nat → Nat → Bi → Prop where
  | base {d h k : Nat} {S : Bi} (old : Limit d S) : Below h k S
  | step {d m h k : Nat} {S : Bi} (b : Nat) (lt : d<h ∨ d=h ∧ m<k)
      (sub : Below d m S) : Below h k (frame d m b S)

theorem Below.holds (s : Below h k S) : Holds S := by
  induction s with
  | base old => exact holdsOld old
  | step _ _ _ ih => exact ih.up

theorem Below.raise (s : Below d m S) (le : d<h ∨ d=h ∧ m≤k) : Below h k S := by
  cases s with
  | base old => exact .base old
  | step b lt sub => exact .step b (by omega) sub

theorem ban (s : Holds S) (t : Below d m T) (le : d<h ∨ d=h ∧ m≤k) :
    ¬ Enters (frame h k b S) T := by
  induction t with
  | base old => exact avoidOld s old
  | step n lt _ ih =>
    intro cmp
    rcases casesFrame s cmp with ⟨a,c,_⟩|dive
    · omega
    exact ih (by omega) dive

theorem reflect (s : Below h k S) (t : Below h k T)
    (cmp : Enters (frame h k b S) (frame h k n T)) : b ≤ n ∧ Enters S T := by
  rcases casesFrame s.holds cmp with ⟨_,_,le,e⟩|dive
  · exact ⟨by omega,e⟩
  exact (ban s.holds t (by omega) dive).elim

theorem Below.mark (s : Below h k T) : FundingTail.hasB (real T) := by
  obtain ⟨_,_,pos,e⟩ := s.holds
  obtain ⟨f⟩ := (NativeBranches.exact ..).mp e
  obtain ⟨i,hi⟩ := bodyMark (X:=_) pos
  exact ⟨f.f i,(f.label i).trans hi⟩

theorem Below.six (s : Below h k T) (mem : U ∈ Spine.firstSix) : ¬ Enters U T := by
  induction s with
  | base old => exact old.six mem
  | step b _ _ ih =>
    obtain ⟨p,F,rfl,pos⟩ := rootBlue mem
    intro cmp
    rcases (constructorLaw ..).mp cmp with ⟨eq,_⟩|⟨i,dive⟩
    · contradiction
    exact ih (terminal ((FanGuard.Tip.guarded 0 _ (by decide : 0<1)).noBlue pos)
      (noLeaf pos) dive).2

theorem Below.split (s : Below h k T) (pos : 0 < a+b) :
    ¬ Enters (splitTree a b X) T := by
  induction s with
  | base p => exact fun cmp => p.split pos (trans old cmp)
  | @step d m i j U n _ _ ih =>
    have block : ¬ Enters (fan 1) (arm 0 d) := fun cmp =>
      (by decide : ¬1≤0) (FanGuard.width (w:=1) (n:=0) cmp)
    intro cmp
    rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,hit⟩|⟨i,dive⟩
    · have x : Enters (body a b X) (arms d m n U (f 0)) := hit 0
      have y : Enters (fan 1) (arms d m n U (f 1)) := hit 1
      have l := (terminal (FanGuard.noBody pos 0 d) (noLeaf (Nat.succ_pos _)) x).1
      have r := (terminal block (noLeaf (Nat.succ_pos _)) y).1
      exact (by decide : (0 : Fin 2) ≠ 1) (inj 0 1 (Fin.ext (l.trans r.symm)))
    have no : ¬ Enters (splitTree a b X) (arm 0 d) :=
      fun e => FanGuard.noBody pos 0 d (fromBody e)
    exact ih (terminal no (noLeaf (Nat.succ_pos _)) dive).2

#print axioms reflect
#print axioms Below.split
end TreeThree.HighFan
