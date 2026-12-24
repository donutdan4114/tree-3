import TreeThree.EightFinal
import TreeThree.ShiftPhase
import TreeThree.PureBudget

/-! A common starting reserve for the two eighth-move rows.
The low trees miss both possible tags, so the same reserve works
even if a different eighth candidate is forbidden. -/
namespace TreeThree.EightFund
open TreeResearch GlobalExchange
open Small (Bi E hit)
open FundingShapes (unary B)
open NativeBranches (Enters real)
open DGoal (Safe)
open EightCover (Candidate)

variable {p Y T : Bi} {w z : FundingShapes.Bi}

theorem tag (z : FundingShapes.Bi) (u : Candidate) : Enters z (EightCover.shape z u) := by
  cases u <;> exact MixedOrder.main _

private theorem fits {a y : FundingShapes.Bi} {q : Bi} (s : T5.Setup p q a (unary B w) y)
    (first : p = DGoal.F ∨ p = DGoal.L) (other : q = DGoal.F ∨ q = DGoal.L)
    (h : Safe T) (u : Candidate) :
    Eight.permit hit p (real (unary B y)) w u T := by
  have inc {X : Bi} (f : X = DGoal.F ∨ X = DGoal.L) : ¬ E X T :=
    f.elim (fun e => e.symm ▸ h.1.2) (fun e => e.symm ▸ h.2)
  have pull {A} (cmp : Enters (unary B w) A) : ¬ E (real A) T := fun e =>
    inc other (ProfileTrees.law.trans s.require (ProfileTrees.law.trans
      ((NativeBranches.exact ..).mp cmp) e))
  exact ⟨⟨⟨⟨⟨h.1.1,inc first⟩,pull s.contains⟩,
    pull (EJ.into (SevenArms.up _) (SevenArms.up _))⟩,pull (MixedOrder.main _)⟩,pull (tag _ u)⟩

theorem allowed (r : Shift.Order p Y w) (u : Candidate) (h : Safe T) :
    Eight.permit hit p Y w u T := by
  rcases r with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact fits T5.chain (.inl rfl) (.inr rfl) h u
  exact fits T5.stars (.inr rfl) (.inl rfl) h u

theorem capital (r : Shift.Order p Y w) (u : EightCover.Candidate) :
    2^999 ≤ 9 + EightClocks.value Small.hit p Y w u := by
  obtain ⟨xs,ok,all,len⟩ := (peakSpec 9 SafeGrowth.Low).1
  have play := (peakSpec 9 (Eight.permit hit p Y w u)).2 xs ok
    (fun X m => allowed r u (all X m).1)
  rw [len] at play
  exact PureBudget.reserve.trans (SafeSeed.seed.trans ((FundingTail.peakMono _ (by decide : 8 ≤ 9)).trans
    (play.trans (Nat.le_add_left _ _))))

#print axioms capital
end TreeThree.EightFund
