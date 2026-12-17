import Std
import CombReplay

namespace SheetBudget
open CombReplay

theorem twicePow (n : Nat) : 2*n≤2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n =>
      have p : 2^1 ≤ 2^(n+1) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.pow_succ]
      omega

theorem seed (k : Nat) : 8*(k+128)*(k+128+1)≤2^(k+128) := by
  induction k with
  | zero => decide
  | succ k ih =>
    let d := k+128
    change 8*d*(d+1)≤2^d at ih
    change 8*(d+1)*(d+1+1)≤2^(d+1)
    have low : 3≤d := by dsimp [d]; omega
    have : 8*(d+1)*(d+1+1)≤2*(8*d*(d+1)) := by
      calc
        _ ≤ (8*(d+1))*(2*d) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ac_rfl
    rw [Nat.pow_succ]
    omega

/-- Conjugating an interval clock x ↦ 2^(A*x) by x ↦ A*x+A costs one
    ordinary tower level. Here A=8B, so 2A≤2^A holds. -/
theorem step (A x : Nat) :
    A*2^(A*x)+A ≤ 2^(A*x+A) := by
  have h := Nat.mul_le_mul_left (2^(A*x)) (twicePow A)
  have pos := Nat.two_pow_pos (A*x)
  have a := Nat.mul_le_mul_left A (show 1≤2^(A*x) by omega)
  rw [Nat.mul_one] at a
  rw [Nat.pow_add]
  rw [show 2*A=A+A by omega,Nat.mul_add,Nat.mul_comm (2^(A*x)) A] at h
  omega

def iterateIntervals (A : Nat) : Nat → Nat → Nat
  | 0,t => t
  | n+1,t => iterateIntervals A n (2^(A*t))

theorem iterBound {A h i : Nat} (initial : A*h+A≤tower i) (n : Nat) :
    A*iterateIntervals A n h+A ≤ tower (i+n) := by
  induction n generalizing h i with
  | zero => exact initial
  | succ n ih =>
    have compare := Nat.pow_le_pow_right (by decide : 0<2) initial
    have next : A*2^(A*h)+A ≤ tower (i+1) := Nat.le_trans (step A h) compare
    have result := ih next
    simpa [iterateIntervals,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using result

theorem charging {B h i : Nat} (big : 128≤B) (clock : h≤B) (resource : B≤tower i) (k : Nat) :
    iterateIntervals (8*B) (k+1) h ≤ tower (i+k+2) := by
  have start := seed (B-128)
  rw [show B-128+128=B by omega] at start
  have upper := Nat.mul_le_mul_left (8*B) (Nat.succ_le_succ clock)
  change (8*B)*(h+1) ≤ (8*B)*(B+1) at upper
  simp only [Nat.mul_add,Nat.mul_one] at upper start
  have p := Nat.pow_le_pow_right (by decide : 0<2) resource
  have a : 8*B*h+8*B ≤ tower (i+1) := by exact Nat.le_trans upper (Nat.le_trans start p)
  have bound := iterBound a (k+1)
  have d := Nat.mul_le_mul_right (iterateIntervals (8*B) (k+1) h) (by omega : 1≤8*B)
  rw [Nat.one_mul] at d
  rw [show (i+1)+(k+1)=i+k+2 by omega] at bound
  omega

#print axioms charging
end SheetBudget
