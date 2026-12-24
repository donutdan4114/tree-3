import TreeThree.YoungBase
import TreeThree.QuadPhaseOptimal

/-! Embed every nonstar initial tree at allowance four in one of
three four-vertex shapes. The later partition argument only uses
avoidance of that shape, so no first-turn saturation is needed. -/
namespace TreeThree.StarFirst
open TreeResearch NativeBranches FundingShapes EJ
open Young (Part below mass Play)
open Small (E)
open MarkedNext (SameTree)
open MultiOrder (Only)
open DModel (Obj raw)
open DPrelude (green)
open T5 (forkTop)
open Shift (Payload)
open NineCover (pos)

variable {T U : Small.Bi} {A D X Y : Bi} {u : Obj} {n m t : Nat}
  {a : Fin n → Bi} {b : Fin m → Bi} {xs : List Small.Bi}

def star := T5.starTop
def skew := T5.pair (green 1) (leaf C)

theorem greenObj (c : Only 1 T) : ∃ x : Obj, ¬ Has (raw x) ∧ SameTree (raw x) T := by
  have h : ¬ E OpeningHC.D.1 T := fun e =>
    absurd (MultiOrder.ideal _ _ _ e c (0 : Fin 2)) (by decide)
  have k : ¬ E OpeningHC.D.2 T := fun e =>
    absurd (MultiOrder.ideal _ _ _ e c (0 : Fin 3)) (by decide)
  obtain ⟨x,f,g,_⟩ := DModel.general h k
  refine ⟨x,?_,g,f⟩
  intro e
  have hit := ProfileTrees.law.trans ((NativeBranches.exact ..).mp e) g
  exact absurd (MultiOrder.ideal _ _ _ hit c (0 : Fin 1)) (by decide)

theorem children (c : ¬ Has (graft C a)) (i) : ¬ Has (a i) :=
  fun h => c (hasNode.mpr ⟨i,h⟩)

theorem mono (e : Enters X Y) : Enters (unary C X) (unary C Y) :=
  SevenArms.rise (xs:=fun _ : Fin 1 => Y) (i:=0) e

theorem singleton (a : Fin 1 → Bi) : graft C a = unary C (a 0) := by
  exact congrArg (graft C) (funext fun i => congrArg a (Subsingleton.elim i 0))

theorem skewBelow (c : ∀ i, ¬ Has (a i)) (k : 2 ≤ n) (i : Fin n)
    (big : 2 ≤ (a i).nodes.length) : Enters skew (graft C a) := by
  let f := Equiv.swap (Fin.castLE k 0) i
  apply (constructorLaw ..).mpr
  refine .inl ⟨rfl,f ∘ Fin.castLE k,
    fun _ _ e => Fin.ext (congrArg (Fin.val (n:=n)) (f.injective e)),?_⟩
  intro j
  rcases EJPrelude.twoCases j with rfl|rfl
  · have eq : (f ∘ Fin.castLE k) 0 = i := Equiv.swap_apply_left ..
    rw [eq]
    exact NineCover.greenEdge (c _) big
  exact DModel.green (c _)

theorem arity (c : ∀ i, ¬ Has (a i)) (k : 3 ≤ n) : Enters star (graft C a) :=
  (constructorLaw ..).mpr (.inl ⟨rfl,Fin.castLE k,
    fun _ _ h => Fin.ext (congrArg (Fin.val (n:=n)) h),fun _ => DModel.green (c _)⟩)

theorem tiny (c : ¬ Has X) (fit : X.nodes.length ≤ 3) :
    ∃ A, Payload A ∧ Enters X A := by
  by_cases large : 3 ≤ X.nodes.length
  · rcases NineCover.greenThree c large with h|h
    · exact ⟨_,.inl rfl,SevenArms.rev h (Nat.le_antisymm large fit)⟩
    exact ⟨_,.inr rfl,SevenArms.rev h (Nat.le_antisymm large fit)⟩
  have no : NineQuad.Straight X := fun e => large (EChain.mono e)
  exact ⟨_,.inl rfl,no.order (Tenth.Four.line 2) c (EChain.blue_not_stem _ _) fit⟩

theorem cover (c : ∀ i, ¬ Has (a i)) (fit : (graft C a).nodes.length ≤ 4)
    (miss : ¬ Enters star (graft C a)) :
    (∃ A, Payload A ∧ Enters (graft C a) (unary C A)) ∨ Enters (graft C a) skew := by
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl|rfl|rfl|k
  · exact .inr ((constructorLaw ..).mpr (.inl ⟨rfl,Fin.elim0,fun i => i.elim0,
      fun i => i.elim0⟩))
  · rw [singleton,T5.unarySize] at fit
    obtain ⟨X,p,h⟩ := tiny (c 0) (by omega)
    rw [singleton]
    exact .inl ⟨X,p,mono h⟩
  · by_cases large : ∃ i, 2 ≤ (a i).nodes.length
    · obtain ⟨i,h⟩ := large
      have e := skewBelow c le_rfl i h
      exact .inr (SevenArms.rev e (Nat.le_antisymm (EChain.mono e) fit))
    have l (i) : Enters (a i) (leaf C) := by
      have small : ¬ 2 ≤ (a i).nodes.length := fun h => large ⟨i,h⟩
      have := pos (a i)
      exact SevenArms.rev (DModel.green (c i)) (by change 1 = _; omega)
    right
    apply (constructorLaw ..).mpr
    refine .inl ⟨rfl,id,fun _ _ e => e,?_⟩
    intro i
    rcases EJPrelude.twoCases i with rfl|rfl
    · exact into (l 0) (SevenArms.up _)
    exact l 1
  exact (miss (arity c k)).elim

theorem starts (c : Only 1 T) (fit : T.n ≤ 4) (bad : ¬ SameTree star T) :
    (∃ A, Payload A ∧ E T (real (unary C A))) ∨ E T (real skew) := by
  obtain ⟨x,g,e⟩ := greenObj c
  have le := e.size.le.trans fit
  have miss : ¬ Enters star (raw x) := by
    intro h
    have cmp := ProfileTrees.law.trans ((NativeBranches.exact ..).mp h) e.1
    exact bad ⟨cmp,DUnique.reverse cmp (Nat.le_antisymm (ProfileTrees.mono cmp) fit)⟩
  cases x with
  | bare => exact (g (EChain.self _)).elim
  | blue => exact (g (hasRoot _)).elim
  | @one n a =>
    rcases cover (children (a:=fun i => raw (a i)) g) le miss with ⟨A,p,h⟩|h
    · exact .inl ⟨A,p,ProfileTrees.law.trans e.2 ((NativeBranches.exact ..).mp h)⟩
    exact .inr (ProfileTrees.law.trans e.2 ((NativeBranches.exact ..).mp h))

#print axioms starts
end TreeThree.StarFirst
