import TreeThree.SortedPairs

/-! Root-fork trees and paths comprise a single sorted-pair game.
The other pieces are independent lines with possibly different
minimum costs. -/
namespace TreeThree.WeakRoot
open TreeResearch

inductive Move where
  | point (x : Sorted.Pair)
  | line (i r : Nat)
  deriving DecidableEq

def below : Move → Move → Prop
  | .point x,.point y => Sorted.lePair x y
  | .line i r,.line j s => i=j ∧ r≤s
  | _,_ => False

def cost (L : List Nat) : Move → Nat
  | .point x => 1+Sorted.weight x
  | .line i r => L[i]?.getD 0+r

def allowed (L : List Nat) : Move → Prop
  | .point x => Sorted.sorted x
  | .line i _ => i<L.length

def Play (s : Nat) (L : List Nat) (xs : List Move) :=
  Legal below (cost L) s xs ∧ ∀ x∈xs, allowed L x

end TreeThree.WeakRoot
