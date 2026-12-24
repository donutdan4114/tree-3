import Fusion

/-! A comparison starting from the whole displayed lower estimate. -/
noncomputable section
namespace TreeBounds.Direct
open Function Diagonal Fusion OrdinalTrees
open scoped Ordinal

theorem room (n : ℕ) : 2^(2*n+1) ≤ jump^[n] 20 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [iterate_succ_apply']
    let u := jump^[n] 20
    have h : 2^(2*n+1) ≤ u := ih
    have a : 20 ≤ u := (iterate_mono_count grows (by decide : 0 < 20)).monotone (Nat.zero_le n)
    have d : 4*u ≤ jump u := by
      have e : F 2 u ≤ F (u:O) u := by
        simpa using finite_level_index (by omega : 0<u) (by omega : 2 ≤ u)
      rw [two_applied] at e
      rw [Nat.mul_comm]
      exact ((Nat.mul_le_mul_left u (by have := Nat.lt_two_pow_self (n:=u); omega : 4 ≤ 2^u)).trans e).trans
        (CombClock.finite_compare (by omega))
    rw [show 2*(n+1)+1 = 2*n+1+2 by omega,Nat.pow_add]
    change _ ≤ jump u
    omega

private theorem carry {g : ℕ → ℕ} (inc : ∀ x, 0 < x → x < g x)
    (lift : ∀ {x y}, 2 ≤ x → x ≤ y → g x ≤ g y) {a b : ℕ} (p : 2 ≤ a) (h : a ≤ b) (n : ℕ) :
    g^[n] a ≤ g^[n] b := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    exact lift (le_trans (by omega : 2 ≤ a+n) (iterate_grows inc (by omega : 0<a) _)) ih

def count (z : ℕ) := Nat.log2 z / 4 + z

theorem logBound {x : ℕ} (six : 6 ≤ x) : 8*x ≤ Nat.log2 (Compare.F x) := by
  have small : (x:O) ≤ S 3 + S 0 :=
    ((Ordinal.nat_lt_omega0 x).trans (omega_lt_S 3)).le.trans (Ordinal.le_add_right _ _)
  have p : 0 < x := by omega
  have le := Standard.finite_level_bound p small endpoint_lt_four.le
  rw [Standard.finite_level_eq x] at le
  have three : F 3 x ≤ F (x:O) x := by simpa using finite_level_index p (by omega : 3 ≤ x)
  rw [ResidualBudget.third] at three
  have a : F 2 (F 2 x) ≤ F (x:O) x :=
    ((iterate_mono_count (fast_grows paperSystem (2:O)) p).monotone
      (by omega : 2 ≤ x)).trans three
  have h : 8*x ≤ F 2 x := by
    rw [two_applied,Nat.mul_comm]
    exact Nat.mul_le_mul_left x (by have := Nat.pow_le_pow_right (by decide : 0 < 2) six; omega)
  apply (Nat.le_log2 (show Compare.F x ≠ 0 by have l : 4*x ≤ Compare.F x := Cascade.output six; omega)).mpr
  rw [two_applied] at a
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
    ((Nat.le_mul_of_pos_left _ (by omega : 0 < F 2 x)).trans (a.trans le))


theorem shift {g : ℕ → ℕ} (inc : ∀ x, 0 < x → x < g x)
    (lift : ∀ {x y}, 2 ≤ x → x ≤ y → g x ≤ g y)
    (enough : ∀ n, 2^(2*n+1) ≤ g^[n] 20)
    {x : ℕ} (six : 6 ≤ x) :
    g^[count (Compare.F x)] (Compare.F x) ≤
      g^[endWeight (Compare.F x) - beginWeight x + 1] 20 := by
  let z := Compare.F x
  have lo : 4*x ≤ z := Cascade.output six
  have reach : z ≤ g^[Nat.log2 z / 2 + 1] 20 := by
    exact (Nat.lt_log2_self (n:=z)).le.trans
      ((Nat.pow_le_pow_right (by decide : 0 < 2)
        (by omega : Nat.log2 z + 1 ≤ 2*(Nat.log2 z / 2 + 1) + 1)).trans (enough _))
  have credit : 8*x ≤ Nat.log2 z := logBound six
  have start : Nat.log2 (x+1) ≤ x :=
    Nat.le_of_lt_succ ((Nat.log2_lt (by omega : x+1 ≠ 0)).mpr Nat.lt_two_pow_self)
  have fee : count z + (Nat.log2 z / 2 + 1) ≤ endWeight z - beginWeight x + 1 := by
    unfold count endWeight beginWeight
    omega
  apply le_trans _ ((iterate_mono_count inc (by decide : 0 < 20)).monotone fee)
  rw [iterate_add_apply g (count z) (Nat.log2 z / 2 + 1)]
  exact carry inc lift (by omega) reach _

theorem atInput {x : ℕ} (six : 6 ≤ x) (h : x ≤ Fusion.limit) :
    (F (ω+ω))^[count (Compare.F x)] (Compare.F x) < TreeThree.Bracket.score first := by
  have rise : jump^[count (Compare.F x)] (Compare.F x) ≤ Diagonal.gain x :=
    shift grows (fun h le => Diagonal.mono (by omega) le) room six
  have cap : Diagonal.gain x ≤ Fusion.cap := Compare.covered _ (by omega) h
  have left : Fusion.cap ≤ lower := (Nat.le_add_left _ _).trans (le_max_right _ _)
  have base : 30 ≤ previous := TreeThree.PhaseBudget.prior.trans (le_max_left _ _)
  have endpt : lower < TreeThree.PhaseBudget.finish lower :=
    lt_of_le_of_lt (Nat.le_add_right _ _) (TreeThree.PhaseBudget.shift (base.trans improves))
  rw [← Diagonal.level]
  exact (rise.trans (cap.trans left)).trans_lt (endpt.trans endpoints.1)

def Z := Compare.F Compare.oldInput

theorem extra :
    (F (ω+ω))^[count Z] Z < TreeThree.Bracket.score first ∧
    TreeThree.Bracket.score first ≤ FriedmanOrderBridge.TREE 3 :=
  ⟨atInput (le_trans (by decide : 6 ≤ 100000000) Larger.triple_large)
    (Ladder.large.le.trans Fusion.paid), Fusion.comparison.2.1⟩

theorem manuscript :
    F (Order.succ (ω + ω)) Z < TreeThree.Bracket.score first ∧
    TreeThree.Bracket.score first ≤ FriedmanOrderBridge.TREE 3 := by
  have p : 0 < Z := Compare.oldPositive.trans (Standard.F_grows _ Compare.oldPositive)
  refine ⟨?_,extra.2⟩
  unfold F
  rw [fast_succ]
  exact ((iterate_mono_count (fast_grows paperSystem (ω + ω)) p).monotone
    (Nat.le_add_left Z (Nat.log2 Z / 4))).trans_lt extra.1

#check manuscript
#print axioms shift
#print axioms extra
#print axioms manuscript
#print axioms atInput
end TreeBounds.Direct
end
