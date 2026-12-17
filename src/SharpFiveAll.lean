import SharpFiveHundred
import AllTreeArithmetic

namespace SharpFive.All
open StandardTree
open CombReplay (tower)
open TowerResidues (last)

/-- Every unrestricted TREE(n), n≥3, has the same funded decimal suffix. -/
theorem fundedDigits (n k : Nat) (large : 3≤n) (bound : k+4≤tower 250) :
    TREE n%10^k=last (k+1)%10^k := by
  obtain ⟨w,funded,eq⟩ := AllTreeArithmetic.identity n large
  rw [eq]
  exact SharpFive.digitsStable k (w-3) (by omega)

theorem hundred (n : Nat) (large : 3≤n) : TREE n%10^100=
    7690275548760900376071959421557083648485131366514498280582114787490400639413352394460301413731794943 := by
  obtain ⟨w,funded,eq⟩ := AllTreeArithmetic.identity n large
  have lower : 252≤w := (TowerResidues.grow 250).trans funded
  rw [eq]
  exact SharpFive.Hundred.suffix (w-3) (by omega)

#print axioms fundedDigits
#print axioms hundred
end SharpFive.All
