import UnrestrictedDecimal
import FriedmanOrderBridge

namespace OrderDecimal
/-- The decimal result stated directly for the independently defined
maximum of indexed histories of finite rooted partial orders. -/
theorem lastDigit : FriedmanOrderBridge.TREE 3 % 10 = 3 := by
  rw [FriedmanOrderBridge.TREE_eq_native]
  exact UnrestrictedDecimal.lastDigit
#print axioms lastDigit
end OrderDecimal
