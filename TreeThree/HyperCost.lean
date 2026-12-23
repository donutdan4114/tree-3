import TreeThree.DiagonalNextPlay

/-! A variable exponential cost. Only arguments at least as large as the
seed need to pay this fee. Applying a fast function twice absorbs the
coefficient increase from one layer to the next. -/
namespace TreeThree.Hyper
open SafeGrowth (gain gainWeak last)
open GoucherRuns (weak)
open BoostNext (gainSteps forward)
open DiagonalNext (Fast)
open MarkerGrowth (iterate)

def Rich (n e : Nat) (g : Nat → Nat) :=
  ∀ x, n ≤ x → 2 * (e * (2^n)^x) + 1 ≤ g x

variable {n e e' : Nat} {g f : Nat → Nat}

theorem bigFee (lo : 20 ≤ n) (he : 1 ≤ e) (x : Nat) : x ≤ e * (2^n)^x := by
  have a : 2 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ n)
  apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ he)
  exact (Nat.lt_two_pow_self (n:=x)).le.trans (Nat.pow_le_pow_left a _)

theorem strong (lo : 20 ≤ n) (h : Rich n e g) (x : Nat) (hx : n ≤ x) :
    e*x+1 ≤ g x := by
  have base := bigFee lo (Nat.le_refl 1) x
  rw [Nat.one_mul] at base
  have le := Nat.mul_le_mul_left e base
  have := h x hx
  omega

theorem seedRich (lo : 20 ≤ n) : Rich n 3 gain := by
  intro x hx
  have square (y : Nat) (hy : 20 ≤ y) : y*y + 3 ≤ 2^(y-1) := by
    induction y,hy using Nat.le_induction with
    | base => decide
    | succ y hy ih =>
      have := Nat.mul_le_mul_right y hy
      rw [show y+1-1 = y-1+1 by omega,Nat.pow_succ,Nat.mul_succ,Nat.succ_mul]
      omega
  have lg : n*x + 3 ≤ 2^(x-1) :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right x hx) _).trans (square x (by omega))
  have lower := (Spine.weakExp (x-1) (by omega)).trans (gainWeak _ (by omega))
  have scale := Nat.pow_le_pow_right (by decide : 0 < 2) (lg.trans lower)
  rw [Nat.pow_add,Nat.pow_mul] at scale
  have upper := Spine.weakExp (gain (x-1)) (by omega)
  have eq : weak (gain (x-1)) = gain x := by
    conv => rhs; rw [gain,show x=x-1+1 by omega,last]
    rfl
  rw [eq] at upper
  have pos : 1 ≤ (2^n)^x := Nat.one_le_pow _ _ (Nat.pow_pos (by decide))
  omega

theorem richUp (lo : 20 ≤ n) (rich : Rich n e g) (fast : Fast g)
    (grow : ∀ x, 20 ≤ x → iterate g 18 x ≤ f x) (le : e' ≤ 2^n * e) :
    Rich n e' f := by
  intro x hx
  have next : x+1 ≤ g x := by
    have := gainSteps fast.1 (lo.trans hx) 1
    change x + 20*1 ≤ g x at this
    omega
  have bound : e' * (2^n)^x ≤ e * (2^n)^(g x) := calc
    _ ≤ (2^n*e) * (2^n)^x := Nat.mul_le_mul_right _ le
    _ = e * (2^n)^(x+1) := by rw [Nat.pow_succ,Nat.mul_comm (2^n) e,
      Nat.mul_right_comm, Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left e (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) next)
  have a := rich (g x) (by omega)
  have b : g (g x) ≤ f x :=
    (forward fast.1 (lo.trans hx) (by decide : 2 ≤ 18)).trans (grow x (lo.trans hx))
  omega

#print axioms bigFee
#print axioms strong
#print axioms seedRich
#print axioms richUp
end TreeThree.Hyper
