import TreeThree.ExtraWidth

/-! Every three additional turns permit at least one complete iteration
of the score on the former finishing value. The lower bound can thus
be strengthened even after projection onto the admissible scores. -/
namespace TreeThree.ScoreRun
open TreeResearch GlobalExchange
open SharedFinish (run next pureEnd)
open PhaseBudget (finish)
open Bracket (score)
open MarkerGrowth (iterate)

theorem shift {t s : Nat} (h : t+3 ≤ s) : next t + 3 ≤ next s := by
  have a := FundingTail.peakMono DGoal.Safe (show t ≤ s by omega)
  unfold next
  omega

theorem pure {t s : Nat} (big : 3 ≤ t) (h : t+3 ≤ s) :
    score (pureEnd t+3) + 1 ≤ pureEnd s := by
  have a := Ternary.floor (by omega : 4 ≤ s)
  have b : peak t (fun _ : Tree 1 => True) ≤ GoucherRuns.weak (s-4) :=
    FundingTail.peakMono _ (by omega : t ≤ s-4+1)
  have c : pureEnd t + 3 ≤ Ternary.finish s := by
    unfold pureEnd Ternary.finish
    omega
  rw [ExtraCap.scoreClose (by unfold pureEnd; omega)]
  exact (ClockMath.closeMono (c.trans (Nat.le_add_right _ _))).trans (Ternary.onward s)

theorem nextScore {x : Nat} : score (finish x+1) ≤ finish (x+3) := by
  let a := run x + 7
  let b := run (x+3) + 7
  have e : run x + 3 ≤ run (x+3) := by
    have h := SharedFinish.strict (by omega : x < x+1)
    have i := SharedFinish.strict (by omega : x+1 < x+2)
    have j := SharedFinish.strict (by omega : x+2 < x+3)
    omega
  have d : 3 ≤ next a := by unfold next a; omega
  have p := pure d (shift (by unfold a b; omega : a+3 ≤ b))
  have f : finish x + 1 ≤ pureEnd (next a) + 3 := by
    change run a - 1 + 1 ≤ run a + 3
    omega
  exact Nat.le_sub_of_add_le ((Nat.add_le_add_right (Bracket.mono f) 1).trans p)

theorem advance (x i : Nat) :
    iterate score i (score (finish x + 1)) ≤ finish (x+3*(i+1)) := by
  induction i with
  | zero => exact nextScore
  | succ i ih =>
    rw [SafeGrowth.last,show x+3*(i+1+1)=x+3*(i+1)+3 by omega]
    exact (Bracket.mono (Nat.le_succ_of_le ih)).trans nextScore

theorem rounded {x : Nat} (h : 30 ≤ x) {k : Nat} (p : 3 ≤ k) :
    iterate score k (score (Bracket.last (finish x)+1)) ≤ finish (x+4*k) := by
  have a : 7 ≤ finish x := by
    have m := PhaseBudget.shift h
    unfold Repeated.climb at m
    omega
  have b : Bracket.last (finish x) ≤ finish x :=
    (Bracket.grows _).trans ((Bracket.inverse a _).mpr le_rfl)
  exact (SafeGrowth.iterMono (g:=score) (fun e => Bracket.mono e) k
    (Bracket.mono (Nat.add_le_add_right b 1))).trans
      ((advance x k).trans (PhaseBudget.rise.monotone (by omega)))

#print axioms pure
#print axioms nextScore
#print axioms rounded
end TreeThree.ScoreRun
