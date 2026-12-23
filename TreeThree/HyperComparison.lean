import TreeThree.HyperMath
import TreeThree.DiagonalNext

/-! Numerical comparisons after charging for the increasing marker size.
Realization of these counts in a tree sequence is a separate statement. -/
namespace TreeThree.HyperCompare
open MarkerGrowth (iterate)
open GoucherRuns (weak)
open SafeBound (base hold held)
open SafeBoost (credit)
open SafeGrowth (gain)
open BoostNext (forward gainSteps)
open Hyper (op gainFast)

noncomputable def reps (e : Nat) := hold ((7+credit)/e)
noncomputable def count (d e : Nat) :=
  14 + credit + iterate (op base d gain) (reps e) base

theorem thirdMargin : DiagonalNext.count + weak DiagonalNext.count + 1 <
    iterate (op base 3 gain) (reps 131-1) base := by
  have b : 14+credit ≤ 69*DiagonalNext.depth+82 := by
    rw [DiagonalNext.depth,held]
    omega
  have c : DiagonalNext.depth+2 ≤ 18*(reps 131-1) := by
    have h := DiagonalNext.enough
    rw [DiagonalNext.depth,held] at h
    rw [DiagonalNext.depth,held,reps,held]
    omega
  exact Hyper.margin SafeBoost.baseSize b c

theorem third : DiagonalNext.count + weak DiagonalNext.count < count 3 131 := by
  have h := forward (Hyper.fast SafeBound.large 3 gainFast).1 SafeBound.large
    (Nat.sub_le (reps 131) 1)
  exact ((Nat.lt_succ_self _).trans thirdMargin).trans_le
    (h.trans (Nat.le_add_left _ _))

/-- Each additional level buys a factor of eighteen in iterations. -/
theorem promote (d j : Nat) {k r : Nat} (h : k ≤ 18^j*r) :
    iterate (op base d gain) k base ≤ iterate (op base (d+j) gain) r base := by
  induction j generalizing r with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at h
    exact forward (Hyper.fast SafeBound.large d gainFast).1 SafeBound.large h
  | succ j ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at h
    exact (ih h).trans (Hyper.compare SafeBound.large (d+j) gainFast r)

theorem monotone {a b : Nat} (ab : a ≤ b) (r : Nat) :
    iterate (op base a gain) r base ≤ iterate (op base b gain) r base := by
  have h := promote a (b-a) (r:=r) (k:=r)
    (Nat.le_mul_of_pos_left r (Nat.pow_pos (by decide)))
  rwa [Nat.add_sub_of_le ab] at h

theorem creditLarge : 8589934594 ≤ credit := by
  have a := SafeBoost.priorSize.trans SafeBoost.amplified.le
  unfold SafeBoost.credit SafeBoost.early
  omega

theorem thirdOffset :
    count 3 131 + weak (count 3 131) <
      iterate (op base 3 gain) (reps 131 + 1) base := by
  let x := iterate (op base 3 gain) (reps 131) base
  have h := Hyper.compare SafeBound.large 2 gainFast (reps 131)
  have size : base + 20*(18*reps 131) ≤ x :=
    (gainSteps (Hyper.fast SafeBound.large 2 gainFast).1 SafeBound.large _).trans h
  have extra : 14+credit ≤ x := by
    have t := SafeBoost.baseSize
    rw [reps,held] at size
    omega
  have big : 20 ≤ x := by have := SafeBound.large; omega
  have gap := Hyper.superOffset (n:=base) SafeBound.large big extra
  rw [← Hyper.eqSuper] at gap
  have more := forward (Hyper.fast SafeBound.large 2 gainFast).1 big (by decide : 1 ≤ 18)
  rw [SafeGrowth.last]
  exact gap.trans_le (more.trans (Hyper.higher SafeBound.large 2 gainFast big))

theorem beatsThird {d e : Nat} (level : 6 ≤ d)
    (steps : reps 131+1 ≤ 18^3*reps e) :
    count 3 131 + weak (count 3 131) < count d e :=
  thirdOffset.trans_le ((promote 3 3 steps).trans
    ((monotone level _).trans (Nat.le_add_left _ _)))

theorem wider : count 3 131 + weak (count 3 131) < count 144 64991 := by
  apply beatsThird (by decide)
  have := creditLarge
  rw [reps,held,reps,held]
  omega

theorem wide :
    DiagonalNext.count + weak DiagonalNext.count < count 144 64991 :=
  (third.trans_le (Nat.le_add_right _ _)).trans wider

theorem wideOffset :
    count 144 64991 + weak (count 144 64991) <
      iterate (op base 144 gain) (reps 64991 + 1) base := by
  let x := iterate (op base 144 gain) (reps 64991) base
  have b := promote 2 5 (Nat.le_refl (18^5*reps 64991))
  have size : base + 20*(18^5*reps 64991) ≤ x :=
    (gainSteps (Hyper.fast SafeBound.large 2 gainFast).1 SafeBound.large _).trans
      (b.trans (monotone (by decide : 2+5 ≤ 144) _))
  have extra : 14+credit ≤ x := by
    have t := creditLarge
    rw [reps,held] at size
    omega
  have big : 20 ≤ x := by have := SafeBound.large; omega
  have gap := Hyper.superOffset (n:=base) SafeBound.large big extra
  rw [← Hyper.eqSuper] at gap
  have lift (d : Nat) (h : 2 ≤ d) : op base 2 gain x ≤ op base d gain x := by
    induction d,h using Nat.le_induction with
    | base => exact Nat.le_refl _
    | succ d _ ih =>
      have more := forward (Hyper.fast SafeBound.large d gainFast).1 big (by decide : 1 ≤ 18)
      exact ih.trans (more.trans (Hyper.higher SafeBound.large d gainFast big))
  rw [SafeGrowth.last]
  exact gap.trans_le (lift 144 (by decide))

theorem capacity : 2^base ≤ 7+credit := by
  have h : base ≤ SafeBoost.early+9 := by unfold SafeBoost.early; omega
  have sz := SafeBoost.baseSize
  have scale := (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans (Spine.weakExp _ (by omega))
  unfold SafeBoost.credit
  omega

theorem steps {e : Nat} (pos : 1 ≤ e) (cap : e ≤ 2^base) :
    reps 64991 + 1 ≤ 18^(base-144) * reps e := by
  have scale : 2*e ≤ 18^(base-144) := calc
    _ ≤ 2^(base+1) := by
      rw [Nat.pow_succ,Nat.mul_comm 2 e]
      exact Nat.mul_le_mul_right 2 cap
    _ ≤ 2^(4*(base-144)) := Nat.pow_le_pow_right (by decide) (by
      have := SafeBoost.baseSize
      omega)
    _ ≤ _ := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide) _
  have head : 1 ≤ (7+credit)/e :=
    (Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.one_mul]; exact cap.trans capacity)
  have one := Nat.le_mul_of_pos_right e head
  have m := Nat.mul_le_mul_right ((7+credit)/e) scale
  rw [Nat.mul_assoc] at m
  have rem := Nat.mod_lt (7+credit) pos
  have div := Nat.mod_add_div (7+credit) e
  rw [reps,held,reps,held]
  omega

theorem variableDepth {e : Nat} (pos : 1 ≤ e) (cap : e ≤ 2^base) :
    count 144 64991 + weak (count 144 64991) < count base e := by
  have h := promote 144 (base-144) (steps pos cap)
  rw [Nat.add_sub_of_le (by have := SafeBoost.baseSize; omega : 144 ≤ base)] at h
  exact wideOffset.trans_le (h.trans (Nat.le_add_left _ _))

#print axioms variableDepth
#print axioms third
#print axioms wider
#print axioms wide
end TreeThree.HyperCompare
