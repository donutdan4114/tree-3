import TreeThree.HyperComparison

/-! Compare repeated one-colour continuations against the additional
iterations available after raising the depth of the hierarchy. -/
namespace TreeThree.HyperCompare
open MarkerGrowth (iterate)
open GoucherRuns (weak)
open SafeGrowth (gain last)
open SafeBound (base held)
open SafeBoost (credit)
open Hyper (op gainFast)
open BoostNext (gainSteps forward)

private theorem step {x d : Nat} (high : 3 ≤ d) (big : 20 ≤ x) :
    x + weak x + 10 ≤ op base d gain x := by
  have cap := Hyper.superOffset (n:=base) SafeBound.large big (Nat.zero_le _)
  rw [Nat.zero_add,← Hyper.eqSuper] at cap
  have s := (Hyper.fast SafeBound.large 2 gainFast).1
  have h := gainSteps s (show 20 ≤ op base 2 gain x by omega) 1
  change op base 2 gain x + 20 ≤ iterate (op base 2 gain) 2 x at h
  have lift (d : Nat) (h : 3 ≤ d) : op base 3 gain x ≤ op base d gain x := by
    induction d,h using Nat.le_induction with
    | base => exact Nat.le_refl _
    | succ d _ ih =>
      have more := forward (Hyper.fast SafeBound.large d gainFast).1 big (by decide : 1 ≤ 18)
      exact ih.trans (more.trans (Hyper.higher SafeBound.large d gainFast big))
  apply Nat.le_trans _ (lift d high)
  exact (show x + weak x + 10 ≤ iterate (op base 2 gain) 2 x by omega).trans
    ((forward s big (by decide : 2 ≤ 18)).trans (Hyper.higher SafeBound.large 2 gainFast big))

private theorem follow {d e : Nat} (high : 3 ≤ d)
    (off : count d e + weak (count d e) < iterate (op base d gain) (reps e+1) base)
    (r : Nat) :
    20 ≤ iterate (fun x => x + weak x + 10) r (count d e) ∧
    iterate (fun x => x + weak x + 10) r (count d e) ≤
      iterate (op base d gain) (reps e+1+r) base := by
  induction r with
  | zero =>
    rw [iterate,Nat.add_zero]
    exact ⟨by have := creditLarge; unfold count; omega,
      (Nat.le_add_right _ _).trans off.le⟩
  | succ r ih =>
    rw [last,← Nat.add_assoc (reps e+1) r 1,last (op base d gain)]
    exact ⟨(ih.1.trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _),
      (step high ih.1).trans ((Hyper.fast SafeBound.large d gainFast).2 ih.2)⟩

theorem spreadBound {d e : Nat} (high : 3 ≤ d)
    (off : count d e + weak (count d e) < iterate (op base d gain) (reps e+1) base)
    (r : Nat) :
    4 * iterate (fun x => x + weak x + 10) r (count d e) ≤
    iterate (op base d gain) (reps e+1+r+2) base := by
  obtain ⟨big,le⟩ := follow high off r
  let x := iterate (op base d gain) (reps e+1+r) base
  have first : 3*x+1 ≤ op base d gain x :=
    (Hyper.fast SafeBound.large d gainFast).1 _ (big.trans le)
  have second : 3*op base d gain x+1 ≤ op base d gain (op base d gain x) :=
    (Hyper.fast SafeBound.large d gainFast).1 _ (by omega)
  rw [show reps e+1+r+2=reps e+1+r+1+1 from rfl,last,last]
  change 4 * _ ≤ op base d gain (op base d gain x)
  change _ ≤ x at le
  omega

theorem firstSpread {r : Nat} (amt : r ≤ credit) :
    4 * iterate (fun x => x + weak x + 10) r (count 3 131) ≤ count 144 64991 := by
  have h : reps 131+1+r+2 ≤ 18^4*reps 64991 := by
    have := creditLarge
    rw [reps,held,reps,held]
    omega
  exact (spreadBound (by decide : 3 ≤ 3) thirdOffset r).trans
    ((promote 3 4 h).trans ((monotone (by decide : 3+4 ≤ 144) _).trans (Nat.le_add_left _ _)))

theorem twice : 2*(count 3 131 + weak (count 3 131)) ≤ count 144 64991 := by
  have h := firstSpread ((by decide : 1 ≤ 8589934594).trans creditLarge)
  change 4 * (count 3 131 + weak (count 3 131) + 10) ≤ count 144 64991 at h
  omega

private theorem reserve {e : Nat} (pos : 1 ≤ e) (cap : e ≤ 2^base) :
    reps 64991 + 2 ≤ 18^(base-145) * reps e := by
  have scale : 2*e ≤ 18^(base-145) := calc
    _ ≤ 2^(base+1) := by
      rw [Nat.pow_succ,Nat.mul_comm 2 e]
      exact Nat.mul_le_mul_right 2 cap
    _ ≤ 2^(4*(base-145)) := Nat.pow_le_pow_right (by decide) (by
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
  have := creditLarge
  rw [reps,held,reps,held]
  omega

/-- The next diagonal can spend its input on repetitions of
the preceding level, starting from the original seed. -/
theorem spend {k x d : Nat} (small : k < x) :
    iterate (op base d gain) k base ≤ op base (d+1) gain x := by
  have c := Hyper.sound SafeBound.large d gainFast
  exact (DiagonalNext.dominant c SafeBound.large k).trans
    (DiagonalNext.highLevel c SafeBound.large small)

theorem spreadTo {e r : Nat} (pos : 1 ≤ e) (cap : e ≤ 2^base)
    (amt : r ≤ count 144 64991) :
    4 * iterate (fun x => x + weak x + 10) r (count 144 64991) ≤ count base e := by
  have big : reps 64991+3 ≤ count 144 64991 := by
    unfold count
    rw [reps,held]
    omega
  have hi := wideOffset.trans_le (monotone (by decide : 144 ≤ 145) _)
  have grow := GoucherRuns.weakGrow (count 144 64991)
  have fit : reps 64991+1+r+2 < iterate (op base 145 gain) (reps 64991+1) base := by omega
  have h := promote 145 (base-145) (reserve pos cap)
  rw [Nat.add_sub_of_le (by have := SafeBoost.baseSize; omega : 145 ≤ base)] at h
  rw [show reps 64991+2=reps 64991+1+1 from rfl,last] at h
  exact (spreadBound (by decide : 3 ≤ 144) wideOffset r).trans
    ((spend fit).trans (h.trans (Nat.le_add_left _ _)))

#print axioms firstSpread
#print axioms twice
#print axioms spreadTo
end TreeThree.HyperCompare
