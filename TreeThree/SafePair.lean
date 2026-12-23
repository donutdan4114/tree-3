import TreeThree.T5
import TreeThree.DModel
import TreeThree.FanGuard

/-! Put an independent one-colour game next to any term of the common
language. Extra green ancestors never create a forbidden blue root. -/
namespace TreeThree.SafePair
open TreeResearch
open Small (E)
open DGoal (Safe F L)
open NativeBranches (real Enters constructorLaw)
open NativeAddresses (present)
open FundingShapes
open EJ (Has into rootChild hasNode)
open DModel (raw view Limited)
open EJPrelude (twoCases blocker)

noncomputable def data (T : Small.Bi) := raw (view T)

theorem represent {T : Small.Bi} (h : Safe T) :
    Has (data T) ∧ Limited (data T) := by
  obtain ⟨_,⟨k⟩⟩ := DModel.original h.1.1
  have pull {p : Small.Bi} {x : Bi} (no : ¬ E p T) (e : E p (real x)) :
      ¬ Enters x (data T) := by
    intro q
    obtain ⟨g⟩ := (NativeBranches.exact ..).mp q
    obtain ⟨f⟩ := e
    exact no ⟨k.comp (g.comp f)⟩
  refine ⟨DModel.mark h.1.1,pull h.1.1.2.1 ?_,pull h.1.1.2.2 ?_,pull h.1.2 ?_,pull h.2 ?_⟩
  all_goals rw [←Patterns.realize_eq]; exact Alphabet.fits_iff.mp (by decide +kernel)

private theorem clear (X : NativeComb.Mono) : ¬ Has (pureC X) := by
  intro h
  obtain ⟨e⟩ := (NativeBranches.exact ..).mp h
  have bad : C = B := e.label (0 : Fin 1)
  contradiction

def pair (a : Bi) (X : NativeComb.Mono) := fork C a (pureC X)

theorem size (a : Bi) (X : NativeComb.Mono) :
    (pair a X).nodes.length = 1 + (a.nodes.length + X.nodes.length) := by
  rw [pair,fork,GoucherSize.sizeGraft]
  simp [List.finRange,List.ofFn_succ,pureC]

theorem good {a : Bi} (h : Has a ∧ Limited a) (X : NativeComb.Mono) :
    Safe (real (pair a X)) := by
  apply DModel.safe
  · exact hasNode.mpr ⟨0,h.1⟩
  apply DModel.limitedNode
  intro i
  rcases twoCases i with rfl|rfl
  · exact h.2
  exact DModel.limitedGreen (clear X)

theorem compare {a b : Bi} (mark : Has a) {X Y : NativeComb.Mono}
    (e : Enters (pair a X) (pair b Y)) :
    Enters a b ∧ (a=b → Enters X Y) := by
  rcases (constructorLaw ..).mp e with ⟨_,f,h,k⟩|⟨i,d⟩
  · have first : f 0 = 0 := by
      rcases twoCases (f 0) with v|v
      · exact v
      have sub := k 0
      rw [v] at sub
      exact (clear Y (into mark sub)).elim
    have second : f 1 = 1 := by
      rcases twoCases (f 1) with v|v
      · have := h _ _ (first.trans v.symm)
        contradiction
      exact v
    have l := k 0
    have r := k 1
    rw [first] at l
    rw [second] at r
    exact ⟨l,fun _ => (FundingTail.pureOrder X Y).mp r⟩
  · have sub : Enters a (pair a X) := rootChild (n:=2) (a:=fun i =>
      if i.val = 0 then a else pureC X) 0
    rcases twoCases i with rfl|rfl
    · change Enters (pair a X) b at d
      refine ⟨into sub d,?_⟩
      intro eq
      have h := EChain.mono d
      rw [size,eq] at h
      omega
    exact (clear Y (into mark (into sub d))).elim

noncomputable def wrap (T : Small.Bi) (U : Tree 1) :=
  real (pair (data T) (present U))

theorem budget {T : Small.Bi} (h : Safe T) (U : Tree 1) :
    (wrap T U).n = 1 + (T.n + U.n) := by
  change (pair (raw (view T)) (present U)).nodes.length = _
  rw [size,DModel.size h.1.1,NativeAddresses.size]

theorem order {S T : Small.Bi} (a : Safe S) (b : Safe T) {X Y : Tree 1}
    (e : E (wrap S X) (wrap T Y)) :
    E S T ∧ (S=T → Nonempty (Embedding X Y)) := by
  obtain ⟨l,r⟩ := compare (a:=data S) (b:=data T) (X:=present X) (Y:=present Y)
    (represent a).1 ((NativeBranches.exact ..).mpr e)
  obtain ⟨f⟩ := (DModel.original a.1.1).1
  obtain ⟨g⟩ := (NativeBranches.exact ..).mp l
  obtain ⟨k⟩ := (DModel.original b.1.1).2
  exact ⟨⟨k.comp (g.comp f)⟩,fun same => BinReplay.see (r (congrArg data same))⟩

#print axioms represent
#print axioms good
#print axioms order
end TreeThree.SafePair
