import DecimalSuffix
import StandardMaximum

namespace Publication
open StandardTree (TREE)
open CombReplay (tower)
open TowerResidues (last)

/-- Target of the outstanding tree reductions. This proposition is not assumed
as an axiom. Every result below takes a witness of it explicitly. -/
def Identity (w : Nat) := tower 250≤w ∧ TREE 3=last (w-3)

theorem symbolic (n : Nat) :
    let u := 2^(1+tower (n+1)/2)
    last (n+2)=(u-1)*(u+1) ∧ 1<u-1 ∧ 1<u+1 := by
  obtain ⟨k,hk,eq⟩ := CombReplay.towerMultiple n
  rw [eq]
  let z := 2^(1+(4*k)/2)
  have square : z*z=4*tower (n+2) := by
    change 2^(1+(4*k)/2)*2^(1+(4*k)/2)=4*2^(tower (n+1))
    rw [←Nat.pow_add,eq,show 1+4*k/2+(1+4*k/2)=2+4*k by omega,Nat.pow_add]
  have large : 2<z := by
    have bound := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤1+4*k/2)
    dsimp [z]; omega
  change last (n+2)=(z-1)*(z+1) ∧ _
  refine ⟨?_,by change 1<z-1 ∧ 1<z+1; omega⟩
  rw [last,←square,Nat.mul_add,Nat.mul_one,Nat.sub_mul,Nat.one_mul]
  have bound := Nat.mul_le_mul_left z (by omega : 1≤z)
  simp only [Nat.mul_one] at bound; omega

theorem fromIdentity {w : Nat} (verified : Identity w) :
    TREE 3%10=3 ∧ 3∣TREE 3 ∧
    (let u := 2^(1+tower (w-4)/2); TREE 3=(u-1)*(u+1) ∧ 1<u-1 ∧ 1<u+1) ∧
    TREE 3%10^20=94460301413731794943 := by
  obtain ⟨fund,e⟩ := verified
  have := TowerResidues.grow 250
  have stage : w-5+2=w-3 := by omega
  have prev : w-5+1=w-4 := by omega
  rw [e]
  refine ⟨?_,?_,?_,DecimalSuffix.twenty _ (by omega)⟩
  · rw [←stage]; exact CombReplay.lastDigit _
  · rw [←stage]; exact TowerResidues.threeDivides _
  · simpa only [stage,prev] using symbolic (w-5)

theorem determinedFromBound {w lower k : Nat} (verified : Identity w) (fund : lower≤w)
    (digits : 10^k+3≤lower) : TREE 3%10^k=last (10^k)%10^k :=
  TowerResidues.determinateDigits verified.2 (by omega)

/-- The value at any sufficiently small comparison height already suffices. -/
theorem modulusFromBound {w m : Nat} (verified : Identity w) (pos : 0<m)
    (fund : m+3≤w) : TREE 3%m=last m%m := by
  rw [verified.2]
  exact TowerResidues.stableLast m pos _ _ (by omega) (by omega)
/-- An explicit number of digits in terms of the manuscript's proposed lower
bound on the start. No logarithms or expanded tower values are required. -/
theorem digitsAtFundedStart {w k : Nat} (verified : Identity w) (cap : 4*k+1≤tower 249) :
    TREE 3%10^k=last (10^k)%10^k := by
  have fund (N j : Nat) (big : 2≤N) (fit : 4*j+1≤tower N) : 10^j+3≤tower (N+1) := by
    have d : 10^j≤16^j := Nat.pow_le_pow_left (by decide : 10≤16) _
    have eq : 16^j=2^(4*j) := (Nat.pow_mul 2 4 j).symm
    rw [eq] at d
    have grow : 2^(4*j)*2≤tower (N+1) := calc
      2^(4*j)*2 = 2^(4*j+1) := (Nat.pow_succ ..).symm
      _ ≤ 2^(tower N) := Nat.pow_le_pow_right (by decide) fit
      _ = tower (N+1) := rfl
    cases j with
    | zero =>
      have large := TowerResidues.grow (N+1)
      simp; omega
    | succ j =>
      have z : 3≤2^(4*(j+1)) := by
        have w := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤4*(j+1))
        omega
      omega
  exact determinedFromBound verified verified.1 (fund 249 k (by decide) cap)

#print axioms digitsAtFundedStart
#print axioms symbolic
#print axioms fromIdentity
#print axioms determinedFromBound
#print axioms modulusFromBound
end Publication
