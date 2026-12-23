import TreeThree.SegmentBound

/-! Iterate a transformation of functions. Each new rank uses the
current input as the number of repetitions of the preceding rank. -/
namespace TreeThree.Band
open MarkerGrowth (iterate)

def times (u : (Nat → Nat) → Nat → Nat) (g : Nat → Nat) : Nat → Nat → Nat
  | 0 => g
  | r+1 => u (times u g r)

def op : Nat → (Nat → Nat) → Nat → Nat
  | 0 => fun g x => iterate g x x
  | d+1 => fun g x => times (op d) g x x

end TreeThree.Band
