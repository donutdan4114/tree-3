import TreeThree.EightFourBase
import TreeThree.EightPrefix
import TreeThree.EightMultiBase

/-! Replaying all cases left by an excluded two-arm forest.
The three smallest special cases keep their original tree. -/
namespace TreeThree.EightFour
open NativeBranches FundingShapes
open EJ (Has into hasRoot rootChild)
open Shift (Clean Payload)
open Eight (Multi)
open T5 (frame arms pair)
open ShiftReplay (Moves)
open Mixed (low)
open EightCover (Candidate)

inductive Form (w : Bi) (u : Candidate) where
  | clean (X : Bi) (b : Has X) (c : Clean X)
  | root
  | stem
  | twin
  | one (X : Bi) (c : Clean X)
  | many (m : Multi w u)

variable {p Y : Small.Bi} {w A X : Bi} {u : Candidate}

def Form.old : Form w u → Bi
  | .clean X _ _ => X
  | .root => unary B w
  | .stem => unary C (unary B w)
  | .twin => pair (unary B w) (unary B w)
  | .one X _ => pair (unary B w) X
  | .many m => m.orig

def Form.out : Form w u → Bi
  | .clean X _ _ => low X
  | .root => unary B w
  | .stem => unary C (unary B w)
  | .twin => pair (unary B w) (unary B w)
  | .one X _ => pair (unary B w) (wrap X)
  | .many m => two (unary B w) m.code

theorem fee (s : Payload w) (i : Form w u) : i.out.nodes.length ≤ i.old.nodes.length+4 := by
  cases i with
  | clean => exact (MixedLow.size _).le
  | root | stem | twin => exact Nat.le_add_right _ _
  | one => rw [Form.old,Form.out,T5Wide.pairSize s.size,T5Wide.pairSize s.size,wrapSize]; omega
  | many m => rw [Form.out,twoSize s.size]; exact Multi.size s m

private theorem none (X : Bi) : arms X (fun _ : Fin 0 => leaf C) = fun _ : Fin 1 => X := by
  funext i
  rw [show i = 0 by omega]
  rfl

theorem valid (r : Shift.Order p Y w) (i : Form w u) : Moves p Y w (real i.out) := by
  cases i with
  | clean X b c => exact lowValid r c b
  | root => exact ShiftGood.valid r .root
  | stem =>
    have h := Eight.plain r (fun _ : Fin 0 => leaf C) (fun _ => Eight.green)
    rw [frame,none] at h
    exact h
  | twin =>
    have h := ShiftGood.valid r (.twin (fun _ : Fin 0 => leaf C) (fun _ => Eight.green))
    rw [Shift.shape,none] at h
    exact h
  | one X c => exact pairValid r (wrapBlue X) (wrapClean c)
  | many m =>
    exact Eight.blue r _ (fun _ : Fin 1 => leaf C) (fun _ => Eight.green)
      (Multi.blue r.payload m) (Multi.clean r.payload m)

theorem separate (s : Payload w) (i : Form w u)
    (n : A ∈ EightPrefix.front (unary B w)) : ¬ Enters A i.out := by
  cases i with
  | clean X _ c => exact EightPrefix.low n ((lowClean c).avoid s)
  | root => exact EightPrefix.root s.size n
  | stem => exact EightPrefix.single s.size n
  | twin => exact EightPrefix.pair s.size n (fun _ => EChain.self _)
  | one X c => exact EightPrefix.pair s.size n (fun e => ((wrapClean c).avoid s e).elim)
  | many m => exact EightPrefix.side s.size n (fun e => ((Multi.clean s m).avoid s e).elim)

theorem lowToMany (s : Payload w) (m : Multi w u) (b : Has A)
    (e : Enters (low A) (two (unary B w) m.code)) : Enters A m.orig := by
  obtain ⟨i,d⟩ := MixedLow.dive (xs:=fun _ : Fin 1 => leaf C) (fun _ => Eight.green) e
  cases i using Fin.cases with
  | zero => exact (Eight.tooBig b s.size.le d).elim
  | succ i =>
    cases i using Fin.cases with
    | zero => exact Multi.reach s m b d
    | succ j => exact (Eight.tooBig b (X:=leaf C) (by decide) d).elim

theorem lowToOne (s : Payload w) (b : Has A)
    (e : Enters (low A) (pair (unary B w) (wrap X))) : Enters A (pair (unary B w) X) := by
  rcases Eight.divePair e with d|d
  · exact (Eight.tooBig b s.size.le d).elim
  rcases Eight.divePair d with d|d
  · exact (Eight.tooBig b (X:=EChain.tag 2) (by decide) d).elim
  exact into (MixedLow.insert _) (into d (rootChild (a:=arms (unary B w) (fun _ : Fin 1 => X)) 1))

#print axioms fee
#print axioms valid
#print axioms separate
#print axioms lowToMany
#print axioms lowToOne
end TreeThree.EightFour
