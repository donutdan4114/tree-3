import TreeThree.SegmentJoin

/-! Each band carries a prescribed number of long blue arms, a row of
short blue arms, and a continuation whose root is green. -/
namespace TreeThree.Band
open NativeBranches FundingShapes GoucherShape GoucherReflect GoucherSize
open NativeComb (Mono)

def arms (a m : Nat) (S : Bi) (i : Fin (a+m+1)) :=
  if i.val < a then long else if i.val < a+m then leaf B else S

def band (a m : Nat) (S : Bi) := graft C (arms a m S)

inductive Line : Bi → Prop where
  | bottom {b : Nat} {X : NativeComb.Mono} (pos : 0 < 0+b) : Line (body 0 b X)
  | step {S : Bi} (a m : Nat) (h : Line S) : Line (band a m S)

@[simp] theorem lastArm (a m : Nat) (S : Bi) :
    arms a m S (Fin.last (a+m)) = S := by
  simp [arms, Nat.not_lt_of_ge (Nat.le_add_right a m)]

/-- Recolouring the continuation gives exactly the body size calculation. -/
theorem size (a m : Nat) (S : Bi) :
    (band a m S).nodes.length = S.nodes.length + (2*a+m+1) := by
  let X : Mono := ⟨S.nodes, S.distinct, S.root, S.prefixClosed, fun _ => 0⟩
  have same : (fun i => (arms a m S i).nodes.length) =
      (fun i => (kids a m X i).nodes.length) := by
    funext i
    unfold arms kids
    split <;> try rfl
    split <;> rfl
  have bound := bodySize a m X
  rw [body, sizeGraft] at bound
  rw [band, sizeGraft, same, bound]
  change 1+2*a+m+S.nodes.length = _
  omega

variable {a b m n : Nat} {S T : Bi} {X : Mono}

theorem drop (cmp : Enters (band a m S) T) : Enters S T := by
  have h := branch (t:=C) (k:=arms a m S) (Fin.last (a+m)) cmp
  rwa [lastArm] at h

theorem Line.mark (h : Line S) : FundingTail.hasB (real S) := by
  induction h with
  | bottom pos => exact bodyMark pos
  | step a m _ ih =>
    apply viaChild _ _ (Fin.last (a+m))
    rwa [lastArm]

theorem Line.noKid (h : Line S) (i : Fin (a+b+1)) : ¬ Enters S (kids a b X i) := by
  induction h with
  | bottom pos => exact noBodyDive pos i
  | step _ _ _ ih => exact fun cmp => ih (drop cmp)

theorem Line.noBlue (h : Line S) : ¬ Enters S (leaf B) :=
  h.noKid (a:=0) (b:=1) (X:=NativeComb.leaf) 0

theorem Line.noLong (h : Line S) : ¬ Enters S long :=
  h.noKid (a:=1) (b:=0) (X:=NativeComb.leaf) 0

theorem avoidBody {a m b : Nat} {X : Mono} {S : Bi} (hs : Line S) :
    ¬ Enters (band a m S) (body 0 b X) := by
  intro cmp
  rcases (constructorLaw ..).mp cmp with ⟨_,f,_,hit⟩ | ⟨i,dive⟩
  · have last := hit (Fin.last (a+m))
    rw [lastArm] at last
    exact hs.noKid _ last
  exact hs.noKid i (drop dive)

/-- Anything excluded by both blue arms must use the unique continuation. -/
private theorem forced {i : Fin (b+n+1)} (longer : ¬ Enters S long)
    (shorter : ¬ Enters S (leaf B)) (h : Enters S (arms b n T i)) :
    i.val = b+n ∧ Enters S T := by
  rw [arms] at h
  split at h
  · exact (longer h).elim
  split at h
  · exact (shorter h).elim
  exact ⟨by omega, h⟩

private theorem longCount (f : Fin (a+m+1) → Fin (b+n+1))
    (inj : ∀ i j, f i = f j → i = j)
    (hit : ∀ i, Enters (arms a m S i) (arms b n T (f i)))
    (last : (f (Fin.last (a+m))).val = b+n) : a ≤ b := by
  let idx (i : Fin a) : Fin (a+m+1) := ⟨i.val, by omega⟩
  have good (i : Fin a) : (f (idx i)).val < b := by
    have first : (idx i).val < a := i.isLt
    have bound : (f (idx i)).val < b+n := by
      have ne : f (idx i) ≠ f (Fin.last (a+m)) := by
        intro eq
        have same := congrArg Fin.val (inj _ _ eq)
        rw [Fin.val_last] at same
        omega
      have different : (f (idx i)).val ≠ (f (Fin.last (a+m))).val :=
        fun eq => ne (Fin.ext eq)
      omega
    have h := hit (idx i)
    rw [arms, if_pos first, arms, if_pos bound] at h
    split at h
    · assumption
    exact (noLeaf (by decide : 0 < 1) h).elim
  let g (i : Fin a) : Fin b := ⟨(f (idx i)).val, good i⟩
  apply NativeChildren.finiteInjection g
  intro i j eq
  have valEq := congrArg Fin.val eq
  have same := congrArg Fin.val (inj (idx i) (idx j) (Fin.ext valEq))
  exact Fin.ext same

/-- Matching the band roots consumes the continuation position, leaving
only long arms available for the long source arms. Otherwise the whole
source enters the target continuation. -/
theorem casesBand (hs : Line S) (cmp : Enters (band a m S) (band b n T)) :
    (a ≤ b ∧ a+m ≤ b+n ∧ Enters S T) ∨ Enters (band a m S) T := by
  rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,hit⟩ | ⟨i,dive⟩
  · have last := hit (Fin.last (a+m))
    rw [lastArm] at last
    obtain ⟨fix,tail⟩ := forced hs.noLong hs.noBlue last
    exact Or.inl ⟨longCount f inj hit fix,
      Nat.le_of_succ_le_succ (NativeChildren.finiteInjection f inj), tail⟩
  · have src := Line.step a m hs
    exact Or.inr (forced src.noLong src.noBlue dive).2

private theorem blueRoot (h : T ∈ Spine.firstSix) :
    ∃ p, ∃ F : Fin p → Bi, T = graft B F ∧ 0 < p := by
  simp [Spine.firstSix,pre] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,_,rfl,by decide⟩
  · exact ⟨2,_,rfl,by decide⟩
  all_goals exact ⟨1,_,rfl,by decide⟩

theorem avoidSix {T S : Bi} (h : T ∈ Spine.firstSix) (hs : Line S) : ¬ Enters T S := by
  obtain ⟨p,F,rfl,pos⟩ := blueRoot h
  have avoid : ¬ Enters (graft B F) long := by
    intro hit
    apply GoucherPre.avoidBody (a:=1) (b:=0) (X:=NativeComb.leaf) (Spine.sixMem h)
    exact (constructorLaw ..).mpr (Or.inr ⟨0, hit⟩)
  induction hs with
  | bottom => exact GoucherPre.avoidBody (Spine.sixMem h)
  | step _ _ _ ih =>
    intro cmp
    rcases (constructorLaw ..).mp cmp with ⟨eq,_⟩ | ⟨i,dive⟩
    · contradiction
    exact ih (forced avoid (noLeaf pos) dive).2

private theorem green {p : Nat} {F : Fin p → Bi} {i : Fin (b+n+1)}
    (pos : 0 < p) (h : Enters (graft C F) (arms b n T i)) :
    i.val = b+n ∧ Enters (graft C F) T := by
  refine forced ?_ (noLeaf pos) h
  intro cmp
  rcases (constructorLaw ..).mp cmp with ⟨eq,_⟩ | ⟨_,dive⟩
  · contradiction
  exact noLeaf pos dive

theorem avoidSplit {a b : Nat} {X : Mono} {T : Bi} (pos : 0 < a+b) (ht : Line T) :
    ¬ Enters (Spine.splitTree a b X) T := by
  induction ht with
  | bottom => exact Spine.splitAvoidBody pos
  | @step T p q _ ih =>
    intro cmp
    rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,hit⟩ | ⟨i,dive⟩
    · have left : Enters (body a b X) (arms p q T (f 0)) := hit 0
      have right : Enters Spine.guardArm (arms p q T (f 1)) := hit 1
      have eq := (green (Nat.succ_pos _) left).1.trans (green (Nat.succ_pos _) right).1.symm
      exact (by decide : (0 : Fin 2) ≠ 1) (inj 0 1 (Fin.ext eq))
    · exact ih (green (Nat.succ_pos _) dive).2

#print axioms size
#print axioms casesBand
#print axioms avoidBody
#print axioms Line.mark
#print axioms avoidSix
#print axioms avoidSplit
end TreeThree.Band
