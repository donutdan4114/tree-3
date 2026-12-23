import TreeThree.Seven
import TreeThree.DiagonalNextBox

/-! The marked trees remaining after the mixed seventh move, with
G(z,z) set aside for the preliminary sequence. -/
namespace TreeThree.Mixed
open NativeBranches FundingShapes
open T5 (frame pair)
open EJ (Has)

def single (z : Bi) := frame z (fun i : Fin 0 => Fin.elim0 i)
def blues (n : Nat) := fun _ : Fin (n+1) => leaf B
def stripe (n : Nat) := T5.arms (leaf B) (fun _ : Fin n => leaf C)
def tip := unary C (leaf C)
def pad {n : Nat} (xs : Fin n → Bi) := T5.arms tip xs

inductive Marked (z : Bi) where
  | root
  | stem
  | blue (n : Nat)
  | green {n : Nat} (xs : Fin (n+1) → Bi) (clear : ∀ i, ¬ Has (xs i))
  | both (X : Bi) (free : ¬ Enters z X) (b : Has X) (g : Enters (leaf C) X)

variable {z : Bi}

def old : Marked z → Bi
  | .root => z
  | .stem => single z
  | .blue n => frame z (blues n)
  | .green xs _ => frame z xs
  | .both X _ _ _ => pair z X

def code : Marked z → Bi
  | .root => z
  | .stem => single z
  | .blue n => frame z (stripe n)
  | .green xs _ => frame z (pad xs)
  | .both X _ _ _ => pair z X

def low (A : Bi) := DiagonalNext.frame (leaf B) 3 A

end TreeThree.Mixed
