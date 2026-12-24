import TreeThree.InsideFiveBridge
import TreeThree.BinSaturation

/-! The marker for at least j nonleaf children at a degree-d vertex.
Only positive j are used. -/
namespace TreeThree.FanCut
open NativeComb (Mono leaf)
open NativeBranches (graft real Enters)
open MarkerRank (unary)
open CompilerMarkers (marker)

def edge := unary leaf

def arms (d j : Nat) (X : Mono) (i : Fin d) :=
  if i.val = 0 then X else if i.val < j then edge else leaf

def crown (d j : Nat) (X : Mono) := graft 0 (arms d j X)

def D (d j : Nat) := crown d j edge

def Low (d j : Nat) (X : Mono) : Prop :=
  ¬ Enters (marker (d+1) 1) X ∧ (j < d → ¬ Enters (D d (j+1)) X)

def Level (d j : Nat) (X : Mono) : Prop := Low d j X ∧ Enters (D d j) X

structure Family (d j : Nat) (f : Nat → Nat → Nat → Mono) : Prop where
  size (a b c : Nat) : (f a b c).nodes.length ≤ 2*d+10+a+b+c
  reflect {a b c x y z : Nat} : Enters (f a b c) (f x y z) → a≤x ∧ b≤y ∧ c≤z
  contains (a b c : Nat) : Level d j (f a b c)

end TreeThree.FanCut
