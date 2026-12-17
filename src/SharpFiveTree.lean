import SharpFiveHundred
import UnrestrictedDecimal

namespace SharpFive.Tree
open CombReplay (tower)
open TowerResidues (last)
open OuterAbsorption (w)

/-- In the original unrestricted TREE(3) proof, the attained height w suffices
for exactly the tower stabilization range k+4≤w. -/
theorem digitsFromHeight (k : Nat) (bound : k+4≤w) :
    StandardTree.TREE 3%10^k=last (k+1)%10^k := by
  rw [UnrestrictedDecimal.identity.2]
  exact SharpFive.digitsStable _ _ (by omega)

theorem fundedDigits (k : Nat) (bound : k+4≤tower 250) :
    StandardTree.TREE 3%10^k=last (k+1)%10^k :=
  digitsFromHeight k (bound.trans UnrestrictedDecimal.identity.1)

theorem hundred : StandardTree.TREE 3%10^100=
    7690275548760900376071959421557083648485131366514498280582114787490400639413352394460301413731794943 := by
  rw [UnrestrictedDecimal.identity.2]
  have lower : 252≤w := (TowerResidues.grow 250).trans UnrestrictedDecimal.identity.1
  exact SharpFive.Hundred.suffix (w-3) (by omega)

#print axioms digitsFromHeight
#print axioms fundedDigits
#print axioms hundred
end SharpFive.Tree
