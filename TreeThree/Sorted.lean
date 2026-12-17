import proofs.Basic

/-!
The sorted two-coordinate game, with or without a free first coordinate.
An endpoint is the initial budget plus the length plus one.
-/
namespace TreeThree.Sorted
open TreeResearch

abbrev Pair := Nat × Nat
abbrev Triple := Nat × Nat × Nat

def ordered (x : Triple) := x.2.1 ≤ x.2.2

def below (x y : Triple) := x.1 ≤ y.1 ∧ x.2.1 ≤ y.2.1 ∧ x.2.2 ≤ y.2.2

def cost (x : Triple) := x.1 + x.2.1 + x.2.2

def Play (t : Nat) (xs : List Triple) :=
  Legal below cost t xs ∧ ∀ x ∈ xs, ordered x

def sorted (x : Pair) := x.1 ≤ x.2

def lePair (x y : Pair) := x.1 ≤ y.1 ∧ x.2 ≤ y.2

def weight (x : Pair) := x.1 + x.2

def Pairs (t : Nat) (xs : List Pair) :=
  Legal lePair weight t xs ∧ ∀ x ∈ xs, sorted x

def Rows (k t : Nat) (xs : List Pair) :=
  Pairs t xs ∧ ∀ x ∈ xs, x.1 < k

def F (t : Nat) := (6+2*(t%2))*2^(t/2)-4

def P (k t : Nat) := 2^k * (t+5-2*k)-4

def delta (s : Nat) := s*(s+1)/2

def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0,t => t
  | n+1,t => iter f n (f t)

end TreeThree.Sorted
