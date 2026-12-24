import CubeBuild

/-! Pay for the next instruction and a fresh clock at every
increase in the weight of the simulated state. -/
noncomputable section
namespace TreeBounds.Cube
open Rose OrdinalTrees DigitClock CombClock NestedClock
open scoped Ordinal

open Function

theorem grows (x : ℕ) (h : 0 < x) : x < call x := fast_grows _ _ _ h

private theorem base {k x m : ℕ} (lo : 2 ≤ x) (pr : 1 ≤ m) (le : k ≤ x) :
    F (k:O) x ≤ F (idx m 0 0) x := by
  apply le_trans _ ((stack (by omega : 1 < x)).monotone pr)
  change _ ≤ F (idx (0+1) 0 0) x
  rw [two]
  apply le_trans _ (block 0 (by omega : 0 < x) (by omega : 1 ≤ x))
  change _ ≤ F (idx 0 (0+1) 0) x
  rw [one]
  simpa [idx] using finite_level_index (show 0 < x by omega) le

private theorem advance {b q : ℕ} (le : b+1 ≤ q) :
    F (Order.succ (idx b 0 0)) q ≤ call q := by
  rw [entry]
  have qp : 0 < q := by omega
  have ord : Monotone (fun m => F (idx m 0 0) q) := by
    apply monotone_nat_of_le_succ
    intro m
    rw [two]
    exact block m qp (Nat.zero_le _)
  apply le_trans _ (ord le)
  change _ ≤ F (idx (b+1) 0 0) q
  rw [two]
  apply le_trans _ (block b qp (by omega : 1 ≤ q))
  change _ ≤ F (idx b (0+1) 0) q
  rw [one,←step]
  exact digit b 0 qp (by omega : 1 ≤ q)

theorem pay {p b : ℕ} (hp : 1000 ≤ p) (hb : 20 ≤ b) :
    F 5 p + 1000*call b ≤ call (p+(b-20)) := by
  let q := p+(b-20)
  let a := idx b 0 0
  let m := F a q
  have pq : p ≤ q := Nat.le_add_right _ _
  have bq : b+1 ≤ q := by unfold q; omega
  have qp : 0 < q := by omega
  have one : F 5 p ≤ m := by
    have mono5 : Monotone (F 5) := by simpa using finite_level_input 5
    apply (mono5 pq).trans
    simpa [m,a] using base (m:=b) (pr:=by omega) (by omega : 2 ≤ q) (by omega : 5 ≤ q)
  have two : call b ≤ m := by rw [entry]; exact input _ _ _ (by omega : b ≤ q)
  have mq : q < m := fast_grows _ _ _ qp
  have three : 1024*m ≤ F a m := by
    have e : F 2 m ≤ F a m := by
      simpa [a] using base (m:=b) (pr:=by omega) (by omega : 2 ≤ m) (by omega : 2 ≤ m)
    rw [two_applied] at e
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : 10 ≤ m))).trans e
  apply le_trans _ (advance bq)
  change _ ≤ fast paperSystem (Order.succ a) q
  rw [fast_succ]
  apply le_trans _ ((iterate_mono_count (fast_grows paperSystem a) qp).monotone
    (by omega : 2 ≤ q))
  change _ ≤ F a m
  omega

def engine : Diagonal.Engine := ⟨call,grows,fun h le => mono (by omega) le,pay,cube⟩
def gain := engine.total

theorem ahead (n : ℕ) : Square.call^[n] 20 ≤ call^[n] 20 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have h := (iterate_mono_count Square.grows (by decide : 0<20)).monotone (Nat.zero_le n)
    change 20 ≤ Square.call^[n] 20 at h
    rw [iterate_succ_apply',iterate_succ_apply']
    exact (faster (by omega)).le.trans (mono (by omega) ih)

theorem strict (x : ℕ) : Square.gain x < gain x := by
  let n := Diagonal.endWeight (Compare.F x) - Diagonal.beginWeight x
  change Square.call^[n+1] 20 < call^[n+1] 20
  have h := (iterate_mono_count Square.grows (by decide : 0<20)).monotone (Nat.zero_le n)
  change 20 ≤ Square.call^[n] 20 at h
  rw [iterate_succ_apply',iterate_succ_apply']
  exact (faster (by omega)).trans_le (mono (by omega) (ahead n))

theorem output {x : ℕ} (six : 6 ≤ x) :
    call^[Direct.count (Compare.F x)] (Compare.F x) ≤ gain x :=
  Direct.shift grows mono (fun n => (Direct.room n).trans ((Square.ahead n).trans (ahead n))) six

theorem successor {x : ℕ} (six : 6 ≤ x) :
    F (Order.succ target) (Compare.F x) < gain x := by
  have big : 4*x ≤ Compare.F x := Cascade.output six
  have steps := Direct.logBound six
  unfold F
  rw [fast_succ]
  exact ((iterate_mono_count grows (by omega : 0 < Compare.F x))
    (by unfold Direct.count; omega : Compare.F x < Direct.count (Compare.F x))).trans_le
    (output six)


#print axioms pay
#print axioms strict
#print axioms successor
end TreeBounds.Cube
end
