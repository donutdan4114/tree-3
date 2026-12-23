import TreeThree.MixedShape
import TreeThree.MixedOrder
import TreeThree.MixedLow

/-! The green-green seventh move allows one side containing green.
That side may itself be a second copy of the large tag. -/
namespace TreeThree.Greens
open NativeBranches FundingShapes EJ
open T5 (frame arms pair high)
open Mixed (tip)

def bs (n : Nat) := fun _ : Fin n => leaf B
def gs (n : Nat) := fun _ : Fin n => leaf C
open Classical in
noncomputable def decorate (X : Bi) := if Has X then X else high X

inductive Marked (z : Bi) where
  | root
  | bare (n : Nat)
  | side (n : Nat) (X : Bi) (g : Enters (leaf C) X) (limit : Enters z X → Enters X z)

variable {z : Bi}

def old : Marked z → Bi
  | .root => z
  | .bare n => frame z (bs n)
  | .side n X _ _ => frame z (arms X (bs n))

noncomputable def code : Marked z → Bi
  | .root => z
  | .bare n => frame z (arms tip (gs n))
  | .side n X _ _ => frame z (arms (decorate X) (gs n))

def low (A : Bi) := pair (leaf B) A

end TreeThree.Greens
