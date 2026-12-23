import TreeThree.FifthClocks

/-! Two branched candidates on the sixth turn. -/
namespace TreeThree.SixGoal
open TreeResearch GlobalExchange
open NativeBranches FundingShapes

noncomputable def branch (z : Bi) (k : Fin 2) := real (T5.pair z (leaf k))

def allowed (p Y : Small.Bi) (z : Bi) (k : Fin 2) (T : Small.Bi) :=
  Fifth.allowed Small.hit p Y T ∧ ¬ Small.E (branch z k) T

noncomputable def cost (p Y : Small.Bi) (z : Bi) (k : Fin 2) :=
  peak 7 (allowed p Y z k)

def Exclude (p Y : Small.Bi) (z : Bi) :=
  ∀ k : Fin 2, 1 + cost p Y z k < Fifth.value Small.hit p Y

end TreeThree.SixGoal
