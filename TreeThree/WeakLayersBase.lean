import TreeThree.SortedPairs

/-! The first two stem layers of the sorted triple game, together
with independent lines at normalized offset two. -/
namespace TreeThree.WeakLayers
open TreeResearch

inductive Move
  | point (x : Sorted.Triple)
  | line (i r : Nat)
  deriving DecidableEq

def below : Move → Move → Prop
  | .point x, .point y => Sorted.below x y
  | .line i r, .line j s => i=j ∧ r≤s
  | _, _ => False

def cost : Move → Nat
  | .point x => Sorted.cost x
  | .line _ r => 2+r

def allowed (l : Nat) : Move → Prop
  | .point x => Sorted.ordered x ∧ x.1 ≤ 1
  | .line i _ => i < l

def Play (d l : Nat) (xs : List Move) := Legal below cost d xs ∧ ∀ x∈xs, allowed l x

def restricted (k : Option Nat) (b : Nat) : Prop :=
  match k with
  | none => True
  | some r => b < r

def cut (k : Option Nat) : Move → Prop
  | .point x => x.1 = 1 → restricted k x.2.1
  | .line _ _ => True

def Rows (d : Nat) (k : Option Nat) (l : Nat) (xs : List Move) :=
  Play d l xs ∧ ∀ x∈xs, cut k x

end TreeThree.WeakLayers
