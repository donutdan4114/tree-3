import TreeThree.Optimum
import TREEnDigits

/-! The common decimal suffix length itself is a pure power tower. -/
namespace TreeThree.Agreement
open CombReplay (tower)
open FriedmanOrderBridge (TREE)
open Layers Bound

/-- Starting turn of the last nonterminal layer. -/
def fourth (t : Nat) := run 4 (top t - 3) t

/-- The index for the number of matching decimal digits. -/
def index (t : Nat) := ack 5 (fourth t - 9) + 2

theorem fourth_ge (t : Nat) : t ≤ fourth t :=
  run_more 4 t (Nat.zero_le (top t - 3))

theorem index_ge (t : Nat) : t ≤ index t + 6 := by
  have := fourth_ge t
  have := ack_lower 5 (fourth t-9)
  unfold index
  omega

theorem lastLayer {t : Nat} (ht : 4096 ≤ t) :
    endpoint t = tower (index t) + 4 := by
  have big := fourth_ge t
  have topBig : 3 ≤ top t := by unfold top; omega
  unfold endpoint
  rw [show top t - 2 = top t - 3 + 1 by omega]
  change step 3 (fourth t) = _
  rw [step,if_neg (by omega),if_neg (by omega)]
  change ack 5 (fourth t - 8) + 7 = _
  have h : ack 5 (fourth t - 8) = ack 4 (ack 5 (fourth t - 9)) := by
    rw [show fourth t - 8 = fourth t - 9 + 1 by omega]
    exact ack_succ_succ 4 _
  rw [h, index, ← ack_four]

theorem normal (r : Nat) :
    TREEn.w r = tower (index (TREEn.u r)) + 4 :=
  (Optimum.height r).trans (lastLayer (Optimum.large r))

/-- A tower at the index of another tower. -/
theorem tree (r : Nat) :
    TREE (r+3) = 4 * tower (tower (index (TREEn.u r)) + 1) - 1 := by
  rw [FriedmanOrderBridge.TREE_eq_native,(TREEn.identity r).2,normal]
  all_goals rfl

theorem common {r s : Nat} (lt : r<s) (k : Nat) :
    TREE (r+3) % 10^k = TREE (s+3) % 10^k ↔ k ≤ tower (index (TREEn.u r)) := by
  rw [FriedmanOrderBridge.TREE_eq_native,FriedmanOrderBridge.TREE_eq_native,
    TREEnDigits.commonDigits r s lt k, normal]
  omega

theorem threeFour (k : Nat) :
    TREE 3 % 10^k = TREE 4 % 10^k ↔ k ≤ tower (index (TREEn.u 0)) :=
  common (r:=0) (s:=1) (by decide) k

theorem suffix (r k : Nat) (hk : k+1 ≤ index (TREEn.u r)) :
    (TREEn.w r - 4) % 10^k = tower (k+1) % 10^k := by
  rw [normal, Nat.add_sub_cancel]
  exact SharpFive.towerStable k _ hk

#print axioms tree
#print axioms threeFour
end TreeThree.Agreement
