import TreeThree.DiagonalNextPlay

/-! Nested replay markers. A level reserves a double spike of higher
arity than all the markers available inside it. -/
namespace TreeThree.Hyper
open NativeBranches (Enters)
open FundingShapes
open DModel (Limited)
open DGoal (Safe)
open DiagonalNext (spike box Avoid restricted contains spikeSize noSmall noFrame noFork inside avoid)
open EJ (into)

def gate : Nat → Bi → Bi
  | 0,t => t
  | d+1,t => spike (d+4) (spike (d+4) t)

def stop (d : Nat) (t : Bi) := spike 3 (spike 1 (gate d t))

def Allowed (d : Nat) (t a : Bi) :=
  Limited a ∧ ∀ (k : Nat), d+3 < k → ∀ u : Bi, (¬ Enters (spike k u) t) → ¬ Enters (spike k u) a

def Layer (P : Small.Bi → Prop) (t : Bi) (A : Small.Bi) := P A ∧ Avoid t A

structure Valid (d : Nat) (t : Bi) (P : Small.Bi → Prop) : Prop where
  safe : ∀ {X}, P X → Safe X
  keep : ∀ {a X A m}, Allowed d t a → P X → P A → P (box a m X A)

variable {d k : Nat} {t a u : Bi} {P : Small.Bi → Prop}

theorem gateLimited (d : Nat) (ht : Limited t) : Limited (gate d t) := by
  cases d with
  | zero => exact ht
  | succ d => exact restricted _ (restricted _ ht)

theorem stopLimited (d : Nat) (ht : Limited t) : Limited (stop d t) :=
  restricted _ (restricted _ (gateLimited d ht))

theorem toGate (d : Nat) (t : Bi) : Enters t (gate d t) := by
  cases d with
  | zero => exact EChain.self _
  | succ d =>
    have pos : 0 < d+4 := by omega
    exact into (contains pos _) (contains pos _)

theorem gateStop (d : Nat) (t : Bi) : Enters (gate d t) (stop d t) :=
  into (contains (by decide : 0 < 1) _) (contains (by decide : 0 < 3) _)

theorem toStop (d : Nat) (t : Bi) : Enters t (stop d t) :=
  into (toGate d t) (gateStop d t)

theorem initial (d : Nat) (t : Bi) : Valid d t Safe :=
  ⟨fun x => x,fun h x a => DiagonalNext.good h.1 x a⟩

/-- For higher arities a new spike must already occur in the old tree. -/
theorem gateAvoid (big : d+3 < k) (no : ¬ Enters (spike k u) t) :
    ¬ Enters (spike k u) (gate d t) := by
  cases d with
  | zero => exact no
  | succ d =>
    have lt : d+4 < k := by omega
    exact noSmall lt (fun _ => noSmall lt (fun _ => no))

theorem stopAvoid (big : d+3 < k) (no : ¬ Enters (spike k u) t) :
    ¬ Enters (spike k u) (stop d t) :=
  noSmall (by omega : 3 < k) (fun _ =>
    noSmall (by omega : 1 < k) (fun _ => gateAvoid big no))

theorem gateAllowed (d : Nat) (ht : Limited t) : Allowed d t (gate d t) :=
  ⟨gateLimited d ht,fun _ big _ => gateAvoid big⟩

theorem stopAllowed (d : Nat) (ht : Limited t) : Allowed d t (stop d t) :=
  ⟨stopLimited d ht,fun _ big _ => stopAvoid big⟩

theorem move (h : Valid d t P) : Valid d (stop d t) P := by
  refine ⟨h.safe,?_⟩
  intro a X A m ok x y
  exact h.keep ⟨ok.1,fun k big u no => ok.2 k big u (stopAvoid big no)⟩ x y

theorem noSelf (pos : 0 < k) (t : Bi) : ¬ Enters (spike k t) t := by
  intro e
  have sz := EChain.mono e
  rw [spikeSize] at sz
  have := Nat.le_mul_of_pos_left t.nodes.length pos
  omega

theorem outer (h : Valid (d+1) t P) : Valid d t (Layer P (gate (d+1) t)) := by
  refine ⟨fun x => h.safe x.1,?_⟩
  intro a X A m ok x y
  have old : Allowed (d+1) t a := ⟨ok.1,fun k big => ok.2 k (by omega)⟩
  refine ⟨h.keep old x.1 y.1,?_⟩
  have no : ¬ Enters (spike (d+4) t) a := ok.2 (d+4) (by omega) t (noSelf (by omega) _)
  intro e
  exact noFork (by omega : 2 < d+4) (noFrame (by omega) no (inside (h.safe x.1) x.2) m)
    (inside (h.safe y.1) y.2) ((NativeBranches.exact ..).mpr e)

theorem store (h : Valid d t P) (ht : Limited t) {X A}
    (x : Layer P (stop d t) X) (a : Layer P (gate d t) A) :
    Layer P (stop d t) (box (gate d t) 1 X A) := by
  refine ⟨h.keep (gateAllowed d ht) x.1 a.1,?_⟩
  have no := noSelf (by decide : 0 < 1) (gate d t)
  intro e
  exact noFork (by decide : 2 < 3) (noFrame (by decide) no (inside (h.safe x.1) x.2) 1)
    (inside (h.safe a.1) (avoid a.2 (gateStop d t))) ((NativeBranches.exact ..).mpr e)

#print axioms initial
#print axioms move
#print axioms outer
#print axioms store
end TreeThree.Hyper
