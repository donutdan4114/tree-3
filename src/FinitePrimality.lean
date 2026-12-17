import AllTreeArithmetic
import Mathlib.Data.Nat.Prime.Defs

/-! The two existential assertions posed in MathOverflow question 510733.
The predicate is the natural-number prime predicate from pinned mathlib. -/
namespace FinitePrimality
open StandardTree (TREE)

theorem notPrimeOfFactors {m a b : Nat} (ha : 1<a) (hb : 1<b) (prod : a*b=m) : ¬Nat.Prime m := by
  intro p
  have smaller : a<m := by
    rw [←prod]
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hb (by omega : 0<a)
  have equals := (Nat.prime_def_lt.mp p).2 a smaller ⟨b,prod.symm⟩
  omega

theorem treeNotPrime (n : Nat) (hn : 2<n) : ¬Nat.Prime (TREE n) := by
  obtain ⟨a,b,ha,hb,prod⟩ := AllTreeArithmetic.composite n (by omega)
  exact notPrimeOfFactors ha hb prod

theorem successorNotPrime (n : Nat) (hn : 1<n) : ¬Nat.Prime (TREE n+1) := by
  obtain ⟨a,b,ha,hb,prod⟩ := AllTreeArithmetic.successorComposite n (by omega)
  exact notPrimeOfFactors ha hb prod

/-- Negation of Conjecture 1. -/
theorem noPrimeTree : ¬∃ n : Nat, 2<n ∧ Nat.Prime (TREE n) :=
  fun ⟨n,hn,hp⟩ => treeNotPrime n hn hp

/-- Negation of Conjecture 2. -/
theorem noPrimeSuccessor : ¬∃ n : Nat, 1<n ∧ Nat.Prime (TREE n+1) :=
  fun ⟨n,hn,hp⟩ => successorNotPrime n hn hp

#print axioms noPrimeTree
#print axioms noPrimeSuccessor
end FinitePrimality
