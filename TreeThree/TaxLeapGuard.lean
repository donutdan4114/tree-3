import TreeThree.TaxLeapPlan

/-! Keep one terminal payload in reserve for a further diagonal.
The condition on the tags is preserved at unbounded finite arities
because the reserved payload has a blue root. -/
namespace TreeThree.TaxLeap.Guard
open NativeBranches (Enters constructorLaw graft)
open FundingShapes
open DModel (Limited)
open DGoal (Safe)
open Hyper (Allowed Layer gate stop toGate toStop stopLimited gateAllowed stopAllowed gateStop
  gateLimited gateAvoid noSelf stopAvoid)
open DiagonalNext (spike box Avoid inside avoid noFork noFrame)
open SafeGrowth (Low)
open EJ (into)
open EChain (tag)

def Free (t : Bi) := ¬ Enters (tag 2) t

theorem nodeFree {k : Nat} {a : Fin k → Bi} (h : ∀ i, Free (a i)) : Free (graft C a) := by
  intro e
  rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨i,q⟩
  · contradiction
  exact h i q

variable {d : Nat} {a t : Bi} {P : Small.Bi → Prop}

theorem spikeFree (k : Nat) (h : Free t) : Free (spike k t) :=
  nodeFree (fun _ => h)

theorem gateFree (d : Nat) (h : Free t) : Free (gate d t) := by
  cases d with
  | zero => exact h
  | succ d => exact spikeFree _ (spikeFree _ h)

theorem stopFree (d : Nat) (h : Free t) : Free (stop d t) :=
  spikeFree _ (spikeFree _ (gateFree _ h))

structure Valid (d : Nat) (t : Bi) (P : Small.Bi → Prop) : Prop where
  safe : ∀ {X}, P X → Safe X
  keep : ∀ {a X A m}, Allowed d t a → (Free t → Free a) → P X → P A → P (box a m X A)

theorem guarded (d : Nat) : Valid d (tag 1) Low := by
  refine ⟨fun x => x.1,?_⟩
  intro a X A m allowed keep x y
  have free : Free (tag 1) := by
    intro e
    have := EChain.mono e
    rw [EChain.tagSize,EChain.tagSize] at this
    omega
  have part : Free (DiagonalNext.frame a m (SafePair.data X)) := by
    apply nodeFree
    intro i
    rw [DiagonalNext.arms]
    split
    · exact inside x.1 x.2
    exact keep free
  refine ⟨DiagonalNext.good allowed.1 x.1 y.1,?_⟩
  intro e
  have cmp : Enters (tag 2) (fork C (DiagonalNext.frame a m (SafePair.data X)) (SafePair.data A)) :=
    (NativeBranches.exact ..).mpr e
  exact (show Free (fork C (DiagonalNext.frame a m (SafePair.data X)) (SafePair.data A)) by
    apply nodeFree
    intro i
    rcases EJPrelude.twoCases i with rfl|rfl
    · exact part
    exact inside y.1 y.2) cmp

theorem move (h : Valid d t P) : Valid d (stop d t) P := by
  refine ⟨h.safe,?_⟩
  intro a X A m ok f x y
  exact h.keep ⟨ok.1,fun k big u no => ok.2 k big u (stopAvoid big no)⟩ (fun p => f (stopFree d p)) x y

theorem outer (h : Valid (d+1) t P) : Valid d t (Layer P (gate (d+1) t)) := by
  refine ⟨fun x => h.safe x.1,?_⟩
  intro a X A m ok f x y
  have old : Allowed (d+1) t a := ⟨ok.1,fun k big => ok.2 k (by omega)⟩
  refine ⟨h.keep old f x.1 y.1,?_⟩
  have no : ¬ Enters (spike (d+4) t) a := ok.2 (d+4) (by omega) t (noSelf (by omega) _)
  intro e
  exact noFork (by omega : 2 < d+4) (noFrame (by omega) no (inside (h.safe x.1) x.2) m)
    (inside (h.safe y.1) y.2) ((NativeBranches.exact ..).mpr e)

theorem store (h : Valid d t P) (ht : Limited t) {X A}
    (x : Layer P (stop d t) X) (a : Layer P (gate d t) A) :
    Layer P (stop d t) (box (gate d t) 1 X A) := by
  refine ⟨h.keep (gateAllowed d ht) (gateFree d) x.1 a.1,?_⟩
  have no := noSelf (by decide : 0 < 1) (gate d t)
  intro e
  exact noFork (by decide : 2 < 3) (noFrame (by decide) no (inside (h.safe x.1) x.2) 1)
    (inside (h.safe a.1) (avoid a.2 (gateStop d t))) ((NativeBranches.exact ..).mpr e)


#print axioms guarded
#print axioms outer
#print axioms store
end TreeThree.TaxLeap.Guard
