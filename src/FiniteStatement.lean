import AllTreeArithmetic

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FiniteStatement

/-- Inspect this statement against the rooted-order definition. -/
theorem uniform : ∀ n : Nat, 3 ≤ n → ∃ w : Nat, CombReplay.tower 250 ≤ w ∧
    FriedmanOrderBridge.TREE n = 4 * CombReplay.tower (w - 3) - 1 :=
  AllTreeArithmetic.orderIdentity

#check @uniform
#print axioms uniform

end FiniteStatement
