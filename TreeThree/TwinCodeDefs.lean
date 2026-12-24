import TreeThree.NineQuadBase

/-! After the twin, marked trees have a single tag. To exchange
the first low move with a later marked tree, use the skipped low
move as a marker and give it two green parents in marked images. -/
namespace TreeThree.Twin
open TreeResearch NativeBranches FundingShapes EJ
open T5 (arms pair)
open Shift (Payload Clean)
open MixedOrder (main frameEnter Fits)

variable {w P A X Y : Bi} {n m : Nat} {xs : Fin n → Bi} {ys : Fin m → Bi}

inductive Form (w P : Bi) where
  | low (A : Bi) (b : Has A) (c : Clean A) (avoid : ¬ Enters P A)
  | root
  | frame {n : Nat} (xs : Fin n → Bi) (c : ∀ i, Clean (xs i))
      (avoid : ∀ i, ¬ Enters P (xs i))

def tag (P : Bi) := unary C (unary C P)

def Form.old : Form w P → Bi
  | .low A .. => A
  | .root => unary B w
  | .frame xs .. => T5.frame (unary B w) xs

def Form.out : Form w P → Bi
  | .low A .. => pair P A
  | .root => tag P
  | .frame xs .. => T5.frame (tag P) xs

def pad (P : Bi) : List Bi :=
  [stem C 5 (pair P (leaf B)),stem C 4 (pair P (leaf B)),stem C 3 (pair P (leaf B)),
   stem C 2 (pair P (leaf B)),stem C 1 (pair P (leaf B))]

theorem padLen (P : Bi) : (pad P).length = 5 := rfl
end TreeThree.Twin
