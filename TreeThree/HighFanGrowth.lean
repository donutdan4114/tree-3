import TreeThree.HighFanPlay

/-! The previous fan depth can now equal the input. Each new outer
height permits a fresh diagonal number of multiplicity levels. -/
namespace TreeThree.HighFan
open GoucherRuns
open FanGuard (Rising iterateGain)
open MarkerGrowth (iterate)

def wave (g : Nat → Nat) : Nat → Nat → Nat
  | 0,x => g x
  | k+1,x => iterate (wave g k) (x+2) x

noncomputable def power : Nat → Nat → Nat
  | 0 => fun x => FanGuard.power x x
  | h+1 => fun x => wave (power h) x x

def unitFee (x : Nat) := x*(x+2)+x+1
def budget (h k x : Nat) := FanGuard.budget x x + (h*x+k)*unitFee x

variable {g : Nat → Nat} {h k b x : Nat}

theorem waveRise (h : Rising g) (k : Nat) : Rising (wave g k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact fun _ lo => iterateGain ih _ _ lo

theorem waveFloor (h : Rising g) (k x : Nat) (lo : 2≤x) : g x ≤ wave g k x := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have a := waveRise h k x lo
    exact ih.trans (iterateGain (waveRise h k) _ _ (lo.trans a))

theorem powerRise (h : Nat) : Rising (power h) := by
  induction h with
  | zero => exact fun x lo => FanGuard.powerRise x x lo
  | succ h ih => exact fun x lo => waveRise ih x x lo

theorem level {a b x : Nat} (ab : a ≤ b) (lo : 2≤x) : power a x ≤ power b x := by
  induction b, ab using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ b _ ih => exact ih.trans (waveFloor (powerRise b) x x lo)

private theorem quartic (lo : 20 ≤ x) : 2*(x*(x*(x*x))) ≤ weak x := by
  apply Nat.le_trans _ (Spine.weakExp x (by omega))
  induction x, lo using Nat.le_induction with
  | base => decide
  | succ x lo ih =>
    have sq := Nat.mul_le_mul_right x lo
    have cube := Nat.mul_le_mul_right (x*x) lo
    have quad := Nat.mul_le_mul_right (x*(x*x)) lo
    rw [Nat.pow_succ]
    simp only [Nat.succ_mul,Nat.mul_succ,Nat.mul_add]
    omega

theorem room (lo : 20 ≤ x) (a : h ≤ x) (c : k ≤ x) :
    budget h k x ≤ 2*weak x := by
  have sq := Nat.mul_le_mul_right x lo
  have cube := Nat.mul_le_mul_right (x*x) lo
  have quad := Nat.mul_le_mul_right (x*(x*x)) lo
  have cap := quartic lo
  have high := Nat.mul_le_mul_right (unitFee x) (Nat.add_le_add (Nat.mul_le_mul_right x a) c)
  unfold budget
  apply Nat.le_trans (Nat.add_le_add_left high _)
  unfold FanGuard.budget unitFee
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_one,Nat.mul_two]
  omega

theorem stack (a : h ≤ x) (c : k+1 ≤ x) (e : b ≤ x) :
    budget h k x + fee h k b ≤ budget h (k+1) x := by
  have cap := Nat.mul_le_mul c (Nat.add_le_add_right a 2)
  have le : fee h k b ≤ unitFee x := by unfold fee unitFee; omega
  unfold budget
  rw [← Nat.add_assoc (h*x) k 1,Nat.succ_mul (h*x+k)]
  omega

theorem reset (h x : Nat) : budget h x x = budget (h+1) 0 x := by
  rw [budget,budget,Nat.succ_mul h,Nat.add_zero]

#print axioms powerRise
#print axioms room
end TreeThree.HighFan
