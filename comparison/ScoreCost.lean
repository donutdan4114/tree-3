import Fusion

/-! The endgame score lies below a single finite diagonal call. This allows
large gaps between hierarchy estimates to survive rounding to scores. -/
noncomputable section
namespace TreeBounds.ScoreCost
open TreeThree.Bound TreeThree.Layers Function
open TreeThree.Bracket (score)
open OrdinalTrees

private theorem succ (m n : ℕ) : F ((↑(m+1 : ℕ)):O) n = (F (m:O))^[n] n := by
  rw [Nat.cast_succ, ← Order.succ_eq_add_one]
  exact fast_succ _ _ _

theorem ackCost (m n : ℕ) : ack m n + 2 ≤ F (m:O) (n+2) := by
  induction m generalizing n with
  | zero =>
    simp only [ack_zero,Nat.cast_zero,F,fast_zero]
    simp
  | succ m ih =>
    rw [succ]
    have aux (j : ℕ) : ack (m+1) j + 2 ≤ (F (m:O))^[j+1] 3 := by
      induction j with
      | zero => exact ih 1
      | succ j prev =>
        rw [ack_succ_succ,iterate_succ_apply']
        exact (ih _).trans (finite_level_input m prev)
    rw [iterate_succ_apply]
    exact (aux n).trans ((finite_level_input m).iterate _
      (by have := fast_grows paperSystem (m:O) (n+2) (by omega)
          change n+2 < F (m:O) (n+2) at this
          omega))

private theorem layerCost (m t : ℕ) : step m t ≤ ack (m+2) t := by
  have diff (j k : ℕ) : ack (m+2) j + k ≤ ack (m+2) (j+k) := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt (ack_step _ _))
  have pos := ack_lower (m+2) t
  unfold step
  split
  · omega
  split
  · omega
  have h := diff (t-(2*m+2)) (2*m+2)
  rw [Nat.sub_add_cancel (by omega)] at h
  omega

theorem small {m t : ℕ} (h : 3 ≤ t) : ack m t + 2 ≤ F ((↑(m+1 : ℕ)):O) t := by
  rw [succ]
  have p := iterate_grows (fast_grows paperSystem (m:O)) (by omega : 0<t) 2
  have e := (ackCost m t).trans (finite_level_input m p)
  apply le_trans _ ((iterate_mono_count (fast_grows paperSystem (m:O))
    (by omega : 0<t)).monotone h)
  exact e

private theorem layers {t n m k : ℕ} (pos : 3 ≤ t) (space : m+n+2 ≤ k) :
    run m n t ≤ (F (k:O))^[n] t := by
  induction n generalizing m with
  | zero => exact le_rfl
  | succ n ih =>
    rw [run,iterate_succ_apply']
    have prev := ih (m:=m+1) (by omega)
    have big : 3 ≤ run (m+1) n t := pos.trans (run_more (m+1) t (Nat.zero_le n))
    apply le_trans _ (finite_level_input k prev)
    apply le_trans _ (finite_level_index (by omega : 0<run (m+1) n t)
      (by omega : m+2+1 ≤ k))
    exact (layerCost _ _).trans ((Nat.le_add_right _ 2).trans (small big))

private theorem finish {u k : ℕ} (pos : 3 ≤ u) (large : 5 ≤ k) :
    4 * CombReplay.tower (u-3) - 1 ≤ (F (k:O))^[2] u := by
  let y := F (k:O) u
  have base : ack 4 u + 2 ≤ y :=
    (small pos).trans (finite_level_index (by omega) large)
  have h := TREEnDigits.towerMono (by omega : u-3 ≤ u+2)
  rw [← ack_four] at h
  have big : 3 ≤ y := by have := ack_lower 4 u; omega
  have a : F 2 y ≤ F (k:O) y := by
    simpa using finite_level_index (by omega : 0<y) (by omega : 2 ≤ k)
  rw [two_applied] at a
  have d : 8*y ≤ y*2^y := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left y (Nat.pow_le_pow_right (by decide : 0<2) big)
  change _ ≤ F (k:O) y
  omega

theorem diagonal {x : ℕ} (lo : 10 ≤ x) : score x ≤ F (x:O) x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show x ≠ 0 by omega)
  let n := top (k+1)-2
  have room : 3+n+2 ≤ k := by unfold n top; omega
  have e : endpoint (k+1) ≤ (F (k:O))^[n] (k+1) := layers (by omega) room
  have a : 3 ≤ endpoint (k+1) :=
    le_trans (by omega : 3 ≤ k+1) (run_more 3 (k+1) (Nat.zero_le n))
  rw [succ]
  apply le_trans _ ((iterate_mono_count (fast_grows paperSystem (k:O))
    (by omega : 0<k+1)).monotone (by omega : 2+n ≤ k+1))
  rw [iterate_add_apply]
  exact (finish a (by omega : 5 ≤ k)).trans ((finite_level_input k).iterate _ e)

#print axioms ackCost
#print axioms diagonal
end TreeBounds.ScoreCost
end
