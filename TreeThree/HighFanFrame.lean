import TreeThree.HighFanOpening

/-! An outer frame has k+1 unary guards, b blue leaves and a final
continuation containing an old marked body. The split opening's
two-leaf side arm cannot enter a unary guard. -/
namespace TreeThree.HighFan
open NativeBranches FundingShapes GoucherShape GoucherSize GoucherReflect
open NativeComb (Mono)
open Guard (refl trans)
open FanGuard (fan arm Limit)

def Holds (T : Bi) := ∃ j X, 0 < 0+j ∧ Enters (body 0 j X) T

def arms (h k b : Nat) (T : Bi) (i : Fin (k+1+b+1)) :=
  if i.val < k+1 then arm 0 h else if i.val < k+1+b then leaf B else T

def frame (h k b : Nat) (T : Bi) := graft C (arms h k b T)

def fee (h k b : Nat) := (k+1)*(h+2)+b+1

variable {a b d h k m n w : Nat} {X : Mono} {S T U : Bi}

@[simp] theorem last (h k b : Nat) (T : Bi) :
    arms h k b T (Fin.last (k+1+b)) = T := by
  simp [arms,Nat.not_lt_of_ge (Nat.le_add_right (k+1) b)]

@[simp] theorem first (h k b : Nat) (T : Bi) : arms h k b T 0 = arm 0 h := by
  simp [arms]

private theorem mass (n a h : Nat) :
    ((List.finRange n).map (fun i => if i.val < a then h+2 else 1)).sum =
      n + min a n * (h+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ_last,List.map_append,List.map_map,List.sum_append]
    simp only [Function.comp_def,Fin.coe_castSucc,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Fin.val_last,ih]
    by_cases lt : n<a
    · rw [if_pos lt,Nat.min_eq_right lt.le,Nat.min_eq_right lt,Nat.succ_mul]
      omega
    rw [if_neg lt,Nat.min_eq_left (by omega : a≤n),Nat.min_eq_left (by omega : a≤n+1)]
    omega

theorem size (h k b : Nat) (T : Bi) :
    (frame h k b T).nodes.length = T.nodes.length + fee h k b := by
  have costs : (fun i : Fin (k+1+b) => (arms h k b T i.castSucc).nodes.length) =
      (fun i => if i.val < k+1 then h+2 else 1) := by
    funext i
    simp only [arms,Fin.coe_castSucc,if_pos i.isLt]
    split
    · exact FanGuard.size _ _
    rfl
  rw [frame,sizeGraft,List.finRange_succ_last,List.map_append,List.map_map,List.sum_append]
  simp only [Function.comp_def,costs,mass,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,last,Nat.min_eq_left (Nat.le_add_right (k+1) b)]
  unfold fee
  rw [Nat.mul_succ (k+1) (h+1)]
  omega

theorem holdsOld (h : Limit w S) : Holds S := by
  induction h with
  | bottom ok => exact ok.1
  | step a m _ ih =>
    obtain ⟨j,X,pos,e⟩ := ih
    refine ⟨j,X,pos,?_⟩
    exact (constructorLaw ..).mpr (.inr ⟨Fin.last (a+m),by rw [Band.lastArm]; exact e⟩)

theorem drop (cmp : Enters (frame h k b S) T) : Enters S T := by
  have e := branch (k:=arms h k b S) (t:=C) (Fin.last (k+1+b)) cmp
  rwa [last] at e

theorem Holds.up (s : Holds S) : Holds (frame h k b S) := by
  obtain ⟨j,X,pos,e⟩ := s
  refine ⟨j,X,pos,?_⟩
  exact (constructorLaw ..).mpr (.inr ⟨Fin.last (k+1+b),by rw [last]; exact e⟩)

theorem Holds.noArm (s : Holds S) : ¬ Enters S (arm 0 h) := by
  obtain ⟨_,_,pos,e⟩ := s
  exact fun cmp => FanGuard.noBody pos _ _ (trans e cmp)

theorem Holds.noBlue (s : Holds S) : ¬ Enters S (leaf B) := by
  obtain ⟨_,_,_,e⟩ := s
  exact fun cmp => noLeaf (Nat.succ_pos _) (trans e cmp)

theorem terminal {i : Fin (k+1+b+1)} (na : ¬ Enters S (arm 0 h))
    (nb : ¬ Enters S (leaf B)) (e : Enters S (arms h k b T i)) :
    i.val=k+1+b ∧ Enters S T := by
  rw [arms] at e
  split at e
  · exact (na e).elim
  split at e
  · exact (nb e).elim
  exact ⟨by omega,e⟩

theorem avoidOld (s : Holds S) (t : Limit w T) : ¬ Enters (frame h k b S) T := by
  obtain ⟨j,X,pos,e⟩ := s
  have into : Enters (Spine.splitTree 0 j X) (frame h k b S) := by
    let f (i : Fin 2) : Fin (k+1+b+1) := if i.val=0 then Fin.last (k+1+b) else 0
    apply (constructorLaw ..).mpr
    refine .inl ⟨rfl,f,?_,?_⟩
    · intro i l eq
      have v := congrArg Fin.val eq
      simp only [f] at v
      split at v <;> split at v <;> simp only [Fin.val_last,Fin.val_zero] at v <;>
        exact Fin.ext (by omega)
    · intro i
      unfold f
      split
      · rwa [last]
      rw [first]
      exact FanGuard.below 0 h
  exact fun cmp => t.split pos (trans into cmp)

#print axioms size
#print axioms avoidOld
end TreeThree.HighFan
