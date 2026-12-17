import FundingTail

/-! A green root with a long and a short class of blue branches and
one wholly green payload, optionally placed below a second green root. -/
namespace TreeThree.GoucherShape
open FundingShapes NativeBranches
open NativeComb (Mono)

def long := unary B (leaf C)
def kids (a b : Nat) (X : Mono) (i : Fin (a+b+1)) :=
  if i.val < a then long else if i.val < a+b then leaf B else pureC X
def body (a b : Nat) (X : Mono) := graft C (kids a b X)
def crown (a b : Nat) (X : Mono) := unary C (body a b X)

def light : Mono := NativeComb.leaf

def pre : List Bi :=
  [unary B (leaf B), fork B (leaf C) (leaf C),
   unary B (fork C (leaf C) (leaf C)),
   unary B (stem C 3 (leaf C)), unary B (stem C 2 (leaf C)),
   unary B (stem C 1 (leaf C)), stem C 3 (leaf B)]

def Stage (a b : Nat) := 0 < a+b

end TreeThree.GoucherShape
