import TreeThree.JointBridge
import TreeThree.BandTail

/-! A single variable arm pays for the replay at every possible
first unmarked turn, using only one third of its allowance. -/
namespace TreeThree.MarkedPay
open TreeResearch GlobalExchange
open Spine (twos taller)
open GoucherRuns (weak)
variable {s : Nat}

theorem pay (large : 2*Trio.initial ≤ s) : 100*s ≤ 2^(1000*s) := by
  have : 1000*s < 2^(1000*s) := Nat.lt_two_pow_self
  omega

theorem big (large : 2*Trio.initial ≤ s) :
    ∃ us : List (Tree 1), TreeLegal (s/3) us ∧ 2^(1000*s) ≤ us.length := by
  have start : 200 ≤ 2*Trio.initial := by decide
  obtain ⟨n,eq⟩ : ∃ n, s/3 = n+15 := ⟨s/3-15,by omega⟩
  have grow : 1000*s ≤ 2^(n+13) := by
    rw [Nat.pow_add]
    have : n < 2^n := Nat.lt_two_pow_self
    norm_num
    omega
  have index : 1000*s ≤ twos (n+13) := by
    rw [twos]
    exact grow.trans (Nat.pow_le_pow_right (by decide) (taller (n+12)))
  obtain ⟨us,play,_,len⟩ := (peakSpec (s/3) (fun _ : Tree 1 => True)).1
  refine ⟨us,play,?_⟩
  rw [len,eq]
  apply le_trans _ (BandTail.weakTower (n+14) (by omega))
  rw [twos]
  exact Nat.pow_le_pow_right (by decide) index

#print axioms pay
#print axioms big
end TreeThree.MarkedPay
