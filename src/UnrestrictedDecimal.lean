import GlobalComb
import DynamicLex

/-! Final consequences for the unrestricted standard three-colour tree game.
The turn w is determined by attained maxima of the actual native subgames. -/
namespace UnrestrictedDecimal
open StandardTree
open OuterAbsorption (w)
open TowerResidues (last)
open CombReplay (tower)

theorem identity : Publication.Identity w :=
  DecimalReduction.identity DynamicLex.antichainBound GlobalComb.front

theorem lastDigit : StandardTree.TREE 3 % 10 = 3 :=
  (Publication.fromIdentity identity).1

theorem consequences : 3∣TREE 3 ∧
    (let u := 2^(1+tower (w-4)/2); TREE 3=(u-1)*(u+1) ∧ 1<u-1 ∧ 1<u+1) ∧
    TREE 3%10^20=94460301413731794943 :=
  (Publication.fromIdentity identity).2

theorem modulus {m : Nat} (positive : 0<m) (bound : m+3≤w) : TREE 3%m=last m%m :=
  Publication.modulusFromBound identity positive bound

theorem digits {k : Nat} (bound : 4*k+1≤tower 249) : TREE 3%10^k=last (10^k)%10^k :=
  Publication.digitsAtFundedStart identity bound

#check lastDigit
#print axioms identity
#print axioms lastDigit
#print axioms consequences
#print axioms modulus
#print axioms digits
end UnrestrictedDecimal
