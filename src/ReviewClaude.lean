import TREEn
import SmallTreeCalibration
import Mathlib.Data.Nat.Prime.Defs

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace ReviewClaude
open StandardTree CombReplay

private theorem fromFactors {a b z : Nat} (p : Nat.Prime z) (ha : 1<a) (hb : 1<b)
    (eq : z=a*b) : False := by
  have lt : a<z := by rw [eq]; simpa using Nat.mul_lt_mul_of_pos_left hb (by omega : 0<a)
  have := (Nat.prime_def_lt.mp p).2 a lt ⟨b,eq⟩
  omega

theorem noPrimeTree : ¬∃ n : Nat, 2<n ∧ Nat.Prime (TREE n) := by
  rintro ⟨n,hn,hp⟩
  obtain ⟨a,b,eq,ha,hb⟩ := TREEn.composite n (by omega)
  exact fromFactors hp ha hb eq

theorem noPrimeSuccessor : ¬∃ n : Nat, 1<n ∧ Nat.Prime (TREE n+1) := by
  rintro ⟨n,hn,hp⟩
  by_cases two : n=2
  · subst n
    exact fromFactors hp (by decide : 1<2) (by decide : 1<2) (by rw [SmallTreeCalibration.TREE_two])
  obtain ⟨w,_,eq⟩ := TREEn.main n (by omega)
  have h := TowerResidues.grow (w-3)
  exact fromFactors hp (by decide : 1<4) (by omega : 1<tower (w-3)) (by omega)

#print axioms noPrimeTree
#print axioms noPrimeSuccessor
end ReviewClaude
