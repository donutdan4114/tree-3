import TreeThree.HyperWindow

/-! The previous projected score fits as a number of diagonal rounds.
The old binary budget fits below the new count. Four ternary steps
then pay for its entire score and three successive doublings. -/
namespace TreeThree.HyperBridge
open ClockMath GoucherRuns
open DiagonalNext (count wLow vLow uLow)
open HyperWindow (startW startV)
open Bracket (score)
open GlobalExchange

variable {c : Nat}

private theorem priorV : vLow ≤ Ternary.finish wLow := by
  have pos : 4 ≤ wLow := by have := DiagonalNext.early; unfold wLow; omega
  exact Nat.max_le.mpr ⟨PhaseBounds.largePhase _,Nat.add_le_add_left (Ternary.floor pos) _⟩

/-- The ternary phase, binary phase and complete comb game can
all be played in succession from the old one-colour budget. -/
theorem oldBinary : Cascade.close (binary vLow) ≤ count + weak count + 1 := by
  have h := closeMono ((binaryMono priorV).trans (PhaseBounds.smallPhase _))
  have b : Cascade.close (binary vLow) ≤ wLow + weak count :=
    h.trans (Ternary.onward wLow)
  unfold wLow at b
  omega

private theorem fitMax {x y z t : Nat} (lt : x < max (max x y) z) (a : y ≤ t) (b : z ≤ t) :
    max (max x y) z ≤ t := by omega

theorem priorBudget (large : count + weak count < c) : uLow ≤ c := by
  have lower := closeLarge (binary vLow)
  have b : binary vLow ≤ c := by have := oldBinary; omega
  have old : Bracket.low ≤ vLow := (Nat.le_max_left _ _).trans
    ((Nat.le_max_left _ _).trans DiagonalNext.previousAtV)
  have small := old.trans ((binaryLarge _).1.trans b)
  have prior := HyperWindow.previous DiagonalNext.early large
  exact fitMax DiagonalNext.strictU (prior.trans (Nat.max_le.mpr ⟨le_rfl,small⟩)) b

theorem scoreWeak {a : Nat} (small : 10 ≤ a) (fit : a ≤ c) : score a < c + weak c := by
  have old := closeMono fit
  rw [←ExtraCap.scoreClose (by omega)] at old
  obtain ⟨xs,ok,_,len⟩ := (peakSpec c CombLevels.Full).1
  have cap : xs.length ≤ weak c := (peakSpec (c+1) (fun _ : TreeResearch.Tree 1 => True)).2
    _ (TreeResearch.relax ok (Nat.le_succ _)) (fun _ _ => trivial)
  rw [len] at cap
  have := LowFork.close c
  omega

theorem single (large : count + weak count < c) : score uLow < c + weak c :=
  scoreWeak HyperWindow.initial (priorBudget large)

private theorem step {x : Nat} (pos : 0 < x) :
    ternary (x+3) = 3 + Cascade.close (binary (ternary x)) := by
  conv => lhs; rw [ternary,nest,if_pos (by omega),Nat.add_sub_cancel]
  rfl

private theorem twice {x : Nat} (pos : 0 < x) : 2 * ternary x ≤ ternary (x+3) := by
  rw [step pos]
  exact (pairLarge _).trans (Nat.le_add_left _ _)

private theorem growth {x n : Nat} (big : 10 ≤ n) (pos : 17 ≤ x)
    (fit : n ≤ x + 11) : 8 * score n ≤ ternary (x+12) := by
  have start : x+11 ≤ ternary x := by
    have b := twice (show 0 < x-3 by omega)
    rw [Nat.sub_add_cancel (by omega : 3 ≤ x)] at b
    have h := (ternaryLarge (x-3)).1
    omega
  have pay := closeMono ((fit.trans start).trans (binaryLarge _).1)
  rw [←ExtraCap.scoreClose (by omega)] at pay
  have a := step (show 0 < x by omega)
  have b : 2 * ternary (x+3) ≤ ternary (x+6) := twice (by omega)
  have d : 2 * ternary (x+6) ≤ ternary (x+9) := twice (by omega)
  have e : 2 * ternary (x+9) ≤ ternary (x+12) := twice (by omega)
  omega

theorem covers (large : count + weak count < c) : 8 * score uLow ≤ startV c := by
  have early := DiagonalNext.early
  have lo := (Nat.pow_le_pow_right (by decide : 0 < 2) early).trans
    (Spine.weakExp count (by omega))
  have step := growth (x:=c-11) HyperWindow.initial (by omega)
    ((priorBudget large).trans (by omega))
  rw [show c-11+12 = startW c by unfold startW; omega] at step
  exact step.trans (Nat.le_max_left _ _)

#print axioms priorBudget
#print axioms single
#print axioms covers
end TreeThree.HyperBridge
