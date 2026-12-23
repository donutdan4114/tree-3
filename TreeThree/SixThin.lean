import TreeThree.SixGoal
import TreeThree.FourLabels
import TreeThree.T5WideFront
import TreeThree.SafeMark

/-! Under either forbidden branch at turn six, a tree containing z has
only two kinds of blue nodes. A blue node is bare or carries precisely
the payload of z, up to isomorphism. Shorten all of the latter to 01. -/
namespace TreeThree.SixThin
open NativeBranches FundingShapes EJ DModel
open Small (E)
open EChain (tag)
open PayloadCode (Free childFree)

def thin : Obj → Bi
  | .bare => leaf B
  | .blue _ _ => tag 1
  | .one xs => graft C (fun i => thin (xs i))

def Uniform (z : Bi) : Obj → Prop
  | .bare => True
  | .blue T _ => Same z (unary B T)
  | .one xs => ∀ i, Uniform z (xs i)

variable {p Y : Small.Bi} {z w : Bi} {x u : Obj}

theorem down (x : Obj) : Enters (thin x) (raw x) := by
  induction x with
  | bare => exact EChain.self _
  | blue T h => exact Ladder.liftBlue (DModel.green h)
  | one xs ih => exact (constructorLaw ..).mpr (.inl ⟨rfl,id,fun _ _ h => h,ih⟩)

theorem unchanged (h : ¬ Enters (tag 1) (thin x)) : thin x = raw x ∧ Uniform z x := by
  induction x with
  | bare => exact ⟨rfl,True.intro⟩
  | blue _ _ => exact (h (EChain.self _)).elim
  | one xs ih =>
    have each := fun i => ih i fun e => h (into e (rootChild (a:=fun j => thin (xs j)) i))
    exact ⟨congrArg (graft C) (funext (fun i => (each i).1)),fun i => (each i).2⟩

theorem tiny (x : Obj) : ¬ Enters (tag 2) (thin x) := by
  induction x with
  | bare =>
    intro e
    have le : 3 ≤ 1 := EChain.mono e
    omega
  | blue =>
    intro e
    have le : 3 ≤ 2 := EChain.mono e
    omega
  | one xs ih =>
    intro e
    rw [thin] at e
    rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨i,d⟩
    · contradiction
    exact ih i d

theorem leafTag (k : Fin 2) : Enters (leaf k) (tag 1) := by
  rcases EJPrelude.twoCases k with rfl|rfl
  · exact hasRoot _
  exact (constructorLaw ..).mpr (.inr ⟨0,EChain.self _⟩)

theorem pairIn {n : Nat} {xs : Fin n → Bi} {i j : Fin n} {A K : Bi} (ne : i ≠ j)
    (a : Enters A (xs i)) (b : Enters K (xs j)) : Enters (T5.pair A K) (graft C xs) := by
  let f (d : Fin 2) := if d = 0 then i else j
  apply (constructorLaw ..).mpr
  refine .inl ⟨rfl,f,?_,?_⟩
  · intro r s eq
    rcases EJPrelude.twoCases r with rfl|rfl <;>
      rcases EJPrelude.twoCases s with rfl|rfl
    · rfl
    · exact (ne eq).elim
    · exact (ne eq.symm).elim
    · rfl
  intro d
  rcases EJPrelude.twoCases d with rfl|rfl
  · exact a
  exact b

theorem uniform (step : Fifth.Follow p Y) (sz : (unary B w).nodes.length = 4)
    (hp : Free p x) (hy : Free Y x) (no : ¬ Enters (T5.pair (unary B w) (tag 1)) (raw x))
    (mark : Enters (unary B w) (raw x)) : Uniform (unary B w) x := by
  induction x with
  | bare =>
    exact True.intro
  | blue T h =>
    have len := FourLabels.bounded step h hp hy
    have le := EChain.mono mark
    have eq : (unary B w).nodes.length = (raw (.blue T h)).nodes.length := by
      rw [raw] at le ⊢
      simp only [unary,GoucherSize.sizeGraft] at le ⊢
      simp [List.finRange,List.ofFn_succ] at le ⊢
      rw [unary,GoucherSize.sizeGraft] at sz
      simp [List.finRange,List.ofFn_succ] at sz
      omega
    exact ⟨mark,(NativeBranches.exact ..).mpr (DUnique.reverse ((NativeBranches.exact ..).mp mark) eq)⟩
  | one xs ih =>
    rw [raw] at mark
    rcases (constructorLaw ..).mp mark with ⟨bad,_⟩|⟨i,d⟩
    · contradiction
    intro j
    by_cases eq : i = j
    · subst j
      exact ih i (childFree hp i) (childFree hy i)
        (fun e => no (into e (rootChild (a:=fun l => raw (xs l)) i))) d
    apply (unchanged (x:=xs j) (z:=unary B w) ?_).2
    intro small
    exact no (pairIn (xs:=fun l => raw (xs l)) eq d (into small (down _)))

theorem reflect (hx : Uniform z x) (hu : Uniform z u) (h : Enters (thin x) (thin u)) :
    Enters (raw x) (raw u) := by
  induction u generalizing x with
  | bare =>
    have no : ¬ Enters (tag 1) (thin x) := by
      intro e
      have le : 2 ≤ 1 := EChain.mono (into e h)
      omega
    rw [← (unchanged (z:=z) no).1]
    exact h
  | blue T k =>
    by_cases has : Enters (tag 1) (thin x)
    · cases x with
      | bare =>
        have le : 2 ≤ 1 := EChain.mono has
        omega
      | blue S l => exact into hx.2 hu.1
      | one xs =>
        rw [thin,thin] at h
        rcases (constructorLaw ..).mp h with ⟨bad,_⟩|⟨i,d⟩
        · contradiction
        have le : 2 ≤ 1 := EChain.mono (into has d)
        omega
    rw [← (unchanged (z:=z) has).1]
    exact into h (down _)
  | one ys ih =>
    rw [thin] at h
    have dive (i) (d : Enters (thin x) (thin (ys i))) : Enters (raw x) (raw (.one ys)) :=
      into (ih i hx (hu i) d) (rootChild (a:=fun j => raw (ys j)) i)
    cases x with
    | bare | blue =>
      rcases (constructorLaw ..).mp h with ⟨bad,_⟩|⟨i,d⟩
      · contradiction
      exact dive i d
    | one xs =>
      rw [thin] at h
      rcases (constructorLaw ..).mp h with ⟨_,f,inj,sub⟩|⟨i,d⟩
      · exact (constructorLaw ..).mpr (.inl
          ⟨rfl,f,inj,fun i => ih (f i) (hx i) (hu (f i)) (sub i)⟩)
      exact dive i d

#print axioms uniform
#print axioms reflect
end TreeThree.SixThin
