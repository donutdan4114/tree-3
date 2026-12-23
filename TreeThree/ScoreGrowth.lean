import TreeThree.DiagonalNextWindow
import TreeThree.ExtraCapBound

/-! Once the four-fork layer is available, every increase in the
initial comb budget raises the final length past a tower indexed by
the entire earlier final length. -/
namespace TreeThree.ScoreGrowth
open Bound Layers Bracket
open CombReplay (tower)
open FriedmanOrderBridge (TREE)

private theorem four {a b : Nat} (lo : 10 ≤ a) (lt : a < b) :
    step 4 a + 5 ≤ step 4 b := by
  have key : ack 6 (a-10+1) = ack 5 (ack 6 (a-10)) := ack_succ_succ _ _
  have grow := ack_double (by decide : 2 ≤ 5) (ack 6 (a-10))
  have old := ack_double (by decide : 2 ≤ 6) (a-10)
  have large := ack_mono_right 6 (by omega : a-10+1 ≤ b-10)
  rw [step,if_neg (by omega),if_neg (by omega),step,if_neg (by omega),if_neg (by omega)]
  change ack 6 (a-10) + 9 + 5 ≤ ack 6 (b-10) + 9
  omega

private theorem leap (n : Nat) : 2 * ack 5 n + 3 ≤ ack 5 (n+1) := by
  rw [ack_succ_succ 4]
  exact ack_double (by decide) _

private theorem height (n : Nat) : tower (4 * tower (ack 5 n + 4) - 1) < ack 5 (n+5) + 4 := by
  have l := leap n
  have p := TREEnDigits.towerMono (show ack 5 n + 4 ≤ ack 5 (n+1)+2 by omega)
  have e : ack 5 (n+2) + 3 = tower (ack 5 (n+1)+2) := by
    rw [ack_succ_succ 4 (n+1)]
    exact ack_four _
  have m : 2 * ack 5 (n+2) + 3 ≤ ack 5 (n+3) := leap (n+2)
  have k : 2 * ack 5 (n+3) + 3 ≤ ack 5 (n+4) := leap (n+3)
  have up := TREEnDigits.towerMono (show 4 * tower (ack 5 n + 4) - 1 ≤ ack 5 (n+4) + 2 by omega)
  have last : ack 5 (n+5)+3 = tower (ack 5 (n+4)+2) := by
    rw [ack_succ_succ 4 (n+4)]
    exact ack_four _
  omega

private theorem three {a b : Nat} (lo : 10 ≤ a) (gap : a+5 ≤ b) :
    tower (4 * tower (step 3 a - 3) - 1) < step 3 b - 3 := by
  have mono := ack_mono_right 5 (by omega : a-8+5 ≤ b-8)
  rw [step,if_neg (by omega),if_neg (by omega),step,if_neg (by omega),if_neg (by omega)]
  change tower (4 * tower (ack 5 (a-8) + 7 - 3) - 1) < ack 5 (b-8) + 7 - 3
  rw [show ack 5 (a-8) + 7 - 3 = ack 5 (a-8) + 4 by omega]
  have := height (a-8)
  omega

private theorem peel (t : Nat) (lo : 10 ≤ t) :
    endpoint t = step 3 (step 4 (run 5 (top t - 4) t)) := by
  rw [endpoint,show top t - 2 = top t - 4 + 1 + 1 by unfold top; omega]
  rfl

theorem separation {a b : Nat} (lo : 10 ≤ a) (lt : a < b) :
    tower (score a) < endpoint b - 3 := by
  have sub : run 5 (top a-4) a < run 5 (top b-4) b :=
    (run_strict _ _ lt).trans_le (run_more _ _ (by unfold top; omega))
  have le : 10 ≤ run 5 (top a-4) a := lo.trans (run_more 5 a (Nat.zero_le _))
  rw [score,peel a lo,peel b (by omega)]
  exact three (le.trans (step_advances _ _)) (four le sub)

theorem doubleJump {a b : Nat} (lo : 10 ≤ a) (lt : a < b) :
    tower (tower (score a)) < score b := by
  have h := separation lo lt
  have le := TREEnDigits.towerStrict h
  have k := TowerResidues.grow (endpoint b - 3)
  unfold score at *
  omega

theorem jump {a b : Nat} (lo : 10 ≤ a) (lt : a < b) :
    tower (score a) < score b :=
  (Nat.le_trans (Nat.le_add_right _ 2) (TowerResidues.grow _)).trans_lt (doubleJump lo lt)

open MarkerGrowth (iterate)

theorem many {a b n : Nat} (lo : 10 ≤ a) (gap : 2*a+n < 2*b) :
    iterate tower n (score a) < score b := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    match n with
    | 0 => exact Bracket.strict (by omega) (by omega : a < b)
    | 1 => exact jump lo (by omega : a < b)
    | k+2 =>
      have mono (t : Nat) {x y : Nat} (h : x ≤ y) : iterate tower t x ≤ iterate tower t y := by
        induction t generalizing x y with
        | zero => exact h
        | succ t more => exact more (TREEnDigits.towerMono h)
      exact (mono k (doubleJump lo (show a < a+1 by omega)).le).trans_lt
        (ih k (by omega) (a:=a+1) (by omega) (by omega))

theorem start : 10 ≤ BoostWindow.uLow := by
  have h : 10 ≤ BoostWindow.wLow := by unfold BoostWindow.wLow BoostNext.count; omega
  have m : BoostWindow.wLow ≤ BoostWindow.vLow :=
    (ClockMath.ternaryLarge _).1.trans ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
  exact (h.trans m).trans ((ClockMath.binaryLarge _).1.trans (Nat.le_max_right _ _))

theorem both :
    tower (score BoostWindow.uLow) < score DiagonalNext.uLow ∧
    score DiagonalNext.uLow ≤ TREE 3 ∧ TREE 3 ≤ score ExtraCap.top ∧
    tower (score ExtraCap.top) < score FourLabels.top := by
  have top := ExtraCap.bounds
  exact ⟨jump start DiagonalNext.strictU,DiagonalNext.bounds.2.2.2.1,top.2.2.2.2.1,
    jump (start.trans (top.1.trans top.2.1)) top.2.2.1⟩

open ClockMath

theorem nextBudget : score BoostWindow.uLow + 5 ≤ DiagonalNext.uLow := by
  have positive : 10 ≤ BoostWindow.vLow := by
    have w : 10 ≤ BoostWindow.wLow := by unfold BoostWindow.wLow BoostNext.count; omega
    exact w.trans ((ternaryLarge _).1.trans ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _)))
  have gain := DiagonalNext.gainV
  have step {x : Nat} (big : 4 < x) :
      binary x = 4 + Cascade.close (binary (x-4)) := by
    rw [binary,nest,if_pos big]
  have half : DiagonalNext.vLow ≤ binary (DiagonalNext.vLow-4) := by
    rw [step (by omega)]
    have g := closeLarge (binary (DiagonalNext.vLow-4-4))
    have k := (binaryLarge (DiagonalNext.vLow-4-4)).1
    omega
  have b : binary BoostWindow.vLow ≤ binary (DiagonalNext.vLow-4) := binaryMono (by omega)
  have f := DiagonalNext.previousAtV
  have h : BoostWindow.uLow ≤ binary (DiagonalNext.vLow-4) := by
    have smaller := BoostWindow.strictU
    unfold BoostWindow.uLow at *
    omega
  have m := closeMono h
  rw [←ExtraCap.scoreClose (by have := start; omega)] at m
  apply le_trans _ (Nat.le_max_right _ _)
  rw [step (by omega)]
  omega

theorem lower :
    iterate tower (score BoostWindow.uLow) (score BoostWindow.uLow) < score DiagonalNext.uLow := by
  have h := closeLarge BoostWindow.uLow
  rw [←ExtraCap.scoreClose (by have := start; omega)] at h
  have := nextBudget
  exact many start (by omega)

#print axioms many
#print axioms doubleJump
#print axioms nextBudget
#print axioms lower
#print axioms separation
#print axioms jump
#print axioms both
end TreeThree.ScoreGrowth
