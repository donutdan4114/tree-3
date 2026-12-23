import TreeThree.SpineGap

/-!
Each group of ordinary rows can be as deep as its current input. A boundary
starts another group, using the previous diagonal as its starting function.
-/
namespace TreeThree.Segment
open GoucherRuns
open MarkerGrowth (iterate)

noncomputable def liftRule (g : Nat → Nat) : Nat → Nat → Nat
  | 0, x => g x
  | k+1, x => iterate (liftRule g k) x x

noncomputable def F : Nat → Nat → Nat
  | 0 => weak
  | r+1 => fun x => liftRule (F r) x x

noncomputable def G (r : Nat) := liftRule (F r)

end TreeThree.Segment
