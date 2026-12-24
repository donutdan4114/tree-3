import TreeThree.NineTime

/-! A common marker for both ninth-move tests. Beside one copy of
the tag, a forest of two or more arms has either no blue side, one
ordinary blue side, or a second tag. The last two cases have exactly
one pure companion after the eighth move. -/
namespace TreeThree.Nine
open NativeBranches FundingShapes EJ
open Shift (Clean)
open T5 (frame arms pair)

structure Marker (M : Bi) : Prop where
  blue : Has M
  clean : Clean M
  size : M.nodes.length ≤ 6
  notLow : ∀ {A}, Has A → ¬ Enters (Mixed.low A) M

inductive Pack (w M : Bi) where
  | plain {n : Nat} (xs : Fin n → Bi) (clear : ∀ i, ¬ Has (xs i)) (many : 2 ≤ n)
  | side (X Y : Bi) (blue : Has X) (clean : Clean X) (avoid : ¬ Enters M X) (clear : ¬ Has Y)
  | twin (Y : Bi) (clear : ¬ Has Y)

variable {w M : Bi}

def Pack.orig : Pack w M → Bi
  | .plain xs _ _ => frame (unary B w) xs
  | .side X Y _ _ _ _ => frame (unary B w) (arms X (fun _ : Fin 1 => Y))
  | .twin Y _ => frame (unary B w) (arms (unary B w) (fun _ : Fin 1 => Y))

def Pack.code : Pack w M → Bi
  | .plain xs _ _ => frame M xs
  | .side X Y _ _ _ _ => pair (pair M X) Y
  | .twin Y _ => pair (unary C (unary C M)) Y

end TreeThree.Nine
