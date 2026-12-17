import TreeThree.Layers

namespace TreeThree.Layers
open Bound

theorem step_strict (m : Nat) {a b : Nat} (h : a < b) : step m a < step m b := by
  have grow := step_advances m b
  have high := ack_double (m:=m+2) (by omega) (b-(2*m+2))
  by_cases low : a < 2*m+1
  · rw [step,if_pos low]
    exact Nat.lt_of_lt_of_le h grow
  by_cases min : a = 2*m+1
  · rw [step,if_neg low,if_pos min,step,if_neg (by omega),if_neg (by omega)]
    omega
  rw [step,if_neg low,if_neg min,step,if_neg (by omega),if_neg (by omega)]
  exact Nat.add_lt_add_right (ack_strict _ (by omega)) _

theorem run_strict (low count : Nat) {a b : Nat} (h : a < b) :
    run low count a < run low count b := by
  induction count generalizing low with
  | zero => exact h
  | succ count ih => exact step_strict low (ih (low+1))

theorem endpoint_strict {a b : Nat} (h : a < b) : endpoint a < endpoint b := by
  unfold endpoint
  apply Nat.lt_of_lt_of_le (run_strict 3 (top a - 2) h)
  apply run_more
  unfold top
  omega

theorem endpoint_ge (t : Nat) : t ≤ endpoint t :=
  run_more 3 t (Nat.zero_le (top t - 2))

end TreeThree.Layers
