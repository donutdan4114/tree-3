import MarkedFrame
namespace MarkedSelection
open NativeCharts (Form)

/-- A chart with three optional resource labels at every recursion centre. -/
inductive Pick where
  | node (k l e : Nat) (run leaves edges : Option (Fin 3)) (kids : List Pick)

def erase : Pick → Form
  | .node k l e _ _ _ kids => .node k l e (kids.map erase)

def labels : Pick → List (Fin 3)
  | .node _ _ _ r l e kids => r.toList ++ l.toList ++ e.toList ++ kids.flatMap labels

def Valid (L : Nat) : Pick → Prop
  | .node k l e r a b kids =>
    (r.isSome=true → L<k) ∧ (a.isSome=true → L<l) ∧ (b.isSome=true → L<e) ∧ ∀c∈kids, Valid L c

def busy (p : Pick) := !(labels p).isEmpty

/-- All selected resources are unary, and at most one child group is occupied at
every vertex. Thus every pair of selected addresses is prefix-comparable. -/
def Linear : Pick → Prop
  | .node _ _ _ _ a b kids =>
    a=none ∧ b=none ∧ (kids.filter busy).length≤1 ∧ ∀c∈kids, Linear c

end MarkedSelection
