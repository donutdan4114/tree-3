import NestedClock
import Direct

/-! Fund a complete ω² clock at each unit of stack progress. Monotonicity
is proved for the particular limit rules used here. -/
noncomputable section
namespace TreeBounds.Square
open Function NestedClock OrdinalTrees
open scoped Ordinal

def call := F ((ω:O) ^ (2:O))

private theorem succ (n i : ℕ) : level n (i+1) = Order.succ (level n i) := by
  unfold level
  rw [Nat.cast_succ i,←add_assoc,Order.succ_eq_add_one]

private theorem up (n : ℕ) {x : ℕ} (p : 0 < x) :
    Monotone (fun i => F (level n i) x) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [succ]
  exact successor_dominates _ _ p

private theorem rise {a : O} (h : Monotone (F a)) : Monotone (F (Order.succ a)) := by
  intro x y le
  unfold F
  rw [fast_succ,fast_succ]
  rcases Nat.eq_zero_or_pos y with rfl|pos
  · obtain rfl := Nat.eq_zero_of_le_zero le
    exact le_rfl
  exact ((h.iterate x) le).trans ((iterate_mono_count (fast_grows _ _) pos).monotone le)

theorem input (n i : ℕ) : Monotone (F (level n i)) := by
  induction n generalizing i with
  | zero =>
    induction i with
    | zero =>
      have e : level 0 0 = ω := by simp [level]
      rw [e]
      intro x y h
      rw [CombClock.omega_apply,CombClock.omega_apply]
      rcases Nat.eq_zero_or_pos y with rfl|hy
      · obtain rfl := Nat.eq_zero_of_le_zero h
        exact le_rfl
      exact (finite_level_input x h).trans (finite_level_index hy h)
    | succ i ih => rw [succ]; exact rise ih
  | succ n rec =>
    induction i with
    | zero =>
      intro x y h
      rw [reset,reset]
      rcases Nat.eq_zero_or_pos y with rfl|hy
      · obtain rfl := Nat.eq_zero_of_le_zero h
        exact le_rfl
      exact (rec x h).trans (up n hy h)
    | succ i ih => rw [succ]; exact rise ih

theorem bottom {x : ℕ} (pos : 0 < x) : call x = F (level (x-1) 0) x := by
  rw [call,squareEntry,level,Nat.sub_add_cancel pos,Nat.cast_zero,add_zero]

theorem mono {x y : ℕ} (lo : 2 ≤ x) (le : x ≤ y) : call x ≤ call y := by
  rw [bottom (by omega),bottom (by omega)]
  have order : StrictMono (fun n => F (level n 0) y) :=
    strictMono_nat_of_lt_succ (strict_reset (by omega))
  exact (input (x-1) 0 le).trans (order.monotone (Nat.sub_le_sub_right le 1))

private theorem base {k x n : ℕ} (lo : 2 ≤ x) (le : k ≤ x) :
    F (k:O) x ≤ F (level n 0) x := by
  have order : StrictMono (fun j => F (level j 0) x) :=
    strictMono_nat_of_lt_succ (strict_reset lo)
  have e : level 0 0 = ω := by simp [level]
  apply le_trans _ (order.monotone (Nat.zero_le n))
  change _ ≤ F (level 0 0) x
  rw [e, CombClock.omega_apply]
  exact finite_level_index (by omega) le

theorem grows (x : ℕ) (p : 0 < x) : x < call x := fast_grows _ _ _ p

private theorem advance {b q : ℕ} (lo : 2 ≤ b) (le : b+1 ≤ q) :
    F (Order.succ (level (b-1) 0)) q ≤ call q := by
  have ord : StrictMono (fun n => F (level n 0) q) :=
    strictMono_nat_of_lt_succ (strict_reset (by omega))
  rw [bottom (by omega)]
  apply le_trans _ (ord.monotone (by omega : b-1+1 ≤ q-1))
  change _ ≤ F (level (b-1+1) 0) q
  rw [reset, ←succ]
  exact up (b-1) (by omega) (by omega : 1 ≤ q)

theorem pay {p b : ℕ} (hp : 1000 ≤ p) (hb : 20 ≤ b) :
    F 5 p + 1000*call b ≤ call (p+(b-20)) := by
  let q := p+(b-20)
  let a := level (b-1) 0
  let m := F a q
  have pq : p ≤ q := Nat.le_add_right _ _
  have bq : b+1 ≤ q := by unfold q; omega
  have qp : 0 < q := by omega
  have one : F 5 p ≤ m := by
    have mono5 : Monotone (F 5) := by simpa using finite_level_input 5
    apply (mono5 pq).trans
    simpa [m,a] using base (n:=b-1) (by omega : 2 ≤ q) (by omega : 5 ≤ q)
  have two : call b ≤ m := by rw [bottom (by omega)]; exact input _ _ (by omega : b ≤ q)
  have mq : q < m := fast_grows _ _ _ qp
  have three : 1024*m ≤ F a m := by
    have e : F 2 m ≤ F a m := by
      simpa [a] using base (n:=b-1) (by omega : 2 ≤ m) (by omega : 2 ≤ m)
    rw [two_applied] at e
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : 10 ≤ m))).trans e
  apply le_trans _ (advance (by omega) bq)
  change _ ≤ fast paperSystem (Order.succ a) q
  rw [fast_succ]
  apply le_trans _ ((iterate_mono_count (fast_grows paperSystem a) qp).monotone
    (by omega : 2 ≤ q))
  change _ ≤ F a m
  omega

def engine : Diagonal.Engine := ⟨call,grows,fun h le => mono (by omega) le,pay,NestedClock.square⟩
def gain := engine.total

theorem faster {x : ℕ} (h : 3 ≤ x) : Diagonal.jump x < call x := by
  rw [Diagonal.level]
  exact strict_gain h

theorem ahead (n : ℕ) : Diagonal.jump^[n] 20 ≤ call^[n] 20 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have h := (iterate_mono_count Diagonal.grows (by decide : 0<20)).monotone (Nat.zero_le n)
    change 20 ≤ Diagonal.jump^[n] 20 at h
    rw [iterate_succ_apply',iterate_succ_apply']
    exact (faster (by omega)).le.trans (mono (by omega) ih)

theorem strict (x : ℕ) : Diagonal.gain x < gain x := by
  let n := Diagonal.endWeight (Compare.F x) - Diagonal.beginWeight x
  change Diagonal.jump^[n+1] 20 < call^[n+1] 20
  have h := (iterate_mono_count Diagonal.grows (by decide : 0<20)).monotone (Nat.zero_le n)
  change 20 ≤ Diagonal.jump^[n] 20 at h
  rw [iterate_succ_apply',iterate_succ_apply']
  exact (faster (by omega)).trans_le (mono (by omega) (ahead n))

theorem output {x : ℕ} (six : 6 ≤ x) :
    call^[Direct.count (Compare.F x)] (Compare.F x) ≤ gain x :=
  Direct.shift grows mono (fun n => (Direct.room n).trans (ahead n)) six

theorem successor {x : ℕ} (six : 6 ≤ x) :
    F (Order.succ ((ω:O) ^ (2:O))) (Compare.F x) < gain x := by
  have big : 4*x ≤ Compare.F x := Cascade.output six
  have steps := Direct.logBound six
  unfold F
  rw [fast_succ]
  exact ((iterate_mono_count grows (by omega : 0 < Compare.F x))
    (by unfold Direct.count; omega : Compare.F x < Direct.count (Compare.F x))).trans_le
    (output six)

#print axioms strict
#print axioms successor
#print axioms pay
#print axioms input
end TreeBounds.Square
end
