import TreeThree.SafePair

namespace TreeThree.SafeGrowth
open DGoal (Safe)
open NativeBranches (real)

def Low (T : Small.Bi) := Safe T ∧ ¬ Small.E (real (EChain.tag 2)) T

end TreeThree.SafeGrowth
