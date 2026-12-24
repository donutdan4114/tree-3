import TreeThree.EightGreen

/-! After excluding the side combination B,GG, all arms beside a blue
side must be green leaves. Their multiplicity is coded by a single chain. -/
namespace TreeThree.EightChain
open NativeBranches FundingShapes EJ
open T5 (frame arms pair)
open Greens (gs)
open ShiftReplay (Moves)
open Small (E)

inductive Item (w : Bi) where
  | low (A : Bi) (blue : Has A) (clean : Shift.Clean A)
  | bare
  | empty
  | single (A : Bi) (clear : ¬ Has A)
  | many {n : Nat} (xs : Fin n → Bi) (clear : ∀ i, ¬ Has (xs i)) (two : 2 ≤ n)
  | blue (X : Bi) (b : Has X) (ok : Shift.Clean X ∨ X = unary B w) (n : Nat)

variable {w : Bi}

def Item.before : Item w → Bi
  | .low X _ _ => X
  | .bare => unary B w
  | .empty => frame (unary B w) (gs 0)
  | .single X _ => pair (unary B w) X
  | .many xs _ _ => frame (unary B w) xs
  | .blue X _ _ n => frame (unary B w) (arms X (gs n))

def Remain (p Y : Small.Bi) (w : Bi) (T : Small.Bi) :=
  Moves p Y w T ∧ ¬ E (Eight.choice (unary B w) .b_gg) T

def runs (n : Nat) := fun _ : Fin (min n 1) => stem C (n-1) (leaf C)

end TreeThree.EightChain
