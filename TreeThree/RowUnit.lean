import TreeThree.RowShift

/-! With one extra vertex, put a blue leaf in the empty blue slot.
If a smaller blue-containing side already occupies the slot, put one
green parent over it. A second full tag stays as it is. -/
namespace TreeThree.Shift
open NativeBranches FundingShapes EJ
open T5 (arms frame)

def unitShape (w : Bi) : Mark → Bi
  | .root => unary B w
  | .plain xs _ => frame (unary B w) (arms (leaf B) xs)
  | .side xs _ X _ _ => frame (unary B w) (arms (unary C X) xs)
  | .twin xs _ => frame (unary B w) (arms (unary B w) xs)

theorem unitTag (w : Bi) (x : Mark) : Enters (unary B w) (unitShape w x) := by
  cases x with
  | root => exact EChain.self _
  | plain | side | twin => exact MixedOrder.main _

end TreeThree.Shift
