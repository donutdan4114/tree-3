import AllTreeArithmetic

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace ReviewCodex
open StandardTree CombReplay

/-- The extra three units are already present before the one-colour tail.
This file can be verified with the Claude modules entirely absent. -/
theorem strong (n : Nat) (hn : 3 ≤ n) :
    ∃ w, tower 250 + 3 ≤ w ∧ FriedmanOrderBridge.TREE n = 4 * tower (w-3) - 1 := by
  obtain ⟨q,rfl⟩ : ∃ q, n=q+1 := ⟨n-1,by omega⟩
  obtain ⟨c,front⟩ := FiniteAbsorption.global q (by omega)
  have fund := FiniteFunding.funded c (by omega)
  obtain ⟨w,hw,tail⟩ := FiniteTerminal.finish (FiniteCut.W c) (by omega)
  rw [FriedmanOrderBridge.TREE_eq_native]
  exact ⟨w,by omega,by omega⟩

#print axioms strong
end ReviewCodex
