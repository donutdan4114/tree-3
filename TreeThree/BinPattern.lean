import NativeChartTheorem
/-! Obstructions to large branching height in the presence of a ternary star. -/
namespace TreeThree.BinPattern
open NativeComb NativeBranches CompilerMarkers NativeChartBounds

def star : Mono := marker 3 1
def cap : Nat → Mono
  | 0 => star
  | n+1 => push true (cap n)

def arms3 (s : Mono) (i : Fin 3) := if i.val = 0 then s else leaf
def triple (s : Mono) : Mono := graft 0 (arms3 s)
def side (s : Mono) := pair star s

end TreeThree.BinPattern
