import TreeThree.Fixed

/-! Tagged tuples of two consecutive dimensions. Comparisons only
occur within one tag and one dimension. -/
namespace TreeThree.Classes
open TreeResearch

structure Cell where
  id : Nat
  vec : List Nat

def below (x y : Cell) := x.id = y.id ∧ CombReplay.fits x.vec y.vec

def cost (x : Cell) := x.vec.sum

def room (m k l : Nat) (x : Cell) :=
  (x.vec.length = m ∧ x.id < k) ∨ (x.vec.length + 1 = m ∧ x.id < l)

abbrev play := Legal below cost

def fitsRoom (m k l : Nat) (xs : List Cell) := ∀ x ∈ xs, room m k l x

end TreeThree.Classes
