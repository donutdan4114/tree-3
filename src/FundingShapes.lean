import NativeComb

namespace FundingShapes
open NativeBranches
abbrev Bi := NativeBranches.Tree 2
def B : Fin 2 := 0
def C : Fin 2 := 1
def leaf (c : Fin 2) : Bi := graft c (d:=0) Fin.elim0
def unary (c : Fin 2) (t : Bi) : Bi := graft c (fun _ : Fin 1 => t)
def fork (c : Fin 2) (s t : Bi) : Bi := graft c (fun i : Fin 2 => if i.val=0 then s else t)
def stem (c : Fin 2) : Nat → Bi → Bi
  | 0,t => t
  | n+1,t => unary c (stem c n t)
-- The right C run in marked ranges over lengths 0,1,... .
def marked (a : Nat) : Nat → Bi
  | 0 => stem C (a+1) (leaf B)
  | y+1 => stem C (a+1) (unary B (stem C y (leaf C)))

def pureC (t : NativeBranches.Tree 1) : Bi :=
  ⟨t.nodes,t.distinct,t.root,t.prefixClosed,fun _ => C⟩
def wrap (t : NativeBranches.Tree 1) : Bi := unary B (pureC t)
end FundingShapes
