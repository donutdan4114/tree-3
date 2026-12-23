import TreeThree.RowShift

/-! After the two blue leaves, at most one side arm besides the tag
contains blue. If it has the tag, it is equivalent to a second tag.
Otherwise that arm is permitted in both opening orders. -/
namespace TreeThree.ShiftClass
open NativeBranches FundingShapes EJ
open DModel (Obj raw view)
open Small (E hit)
open T5 (Setup Good frame arms)
open Shift (Clean Mark shape)
open PayloadCode (Free childFree)

variable {p q T Y : Small.Bi} {a w y z : Bi} {x : Obj} {n : Nat}

private theorem twoBlue {us : Fin n → Obj} {i j : Fin n} (ne : i ≠ j)
    (b : Has (raw (us i))) (g : Has (raw (us j))) :
    Enters (SixClass.twoSides z B B) (frame z (fun k => raw (us k))) := by
  apply MixedOrder.frameEnter
  let f : Fin 2 → Fin n := fun t => if t=0 then i else j
  refine ⟨f,?_,?_⟩
  · intro s t e
    rcases EJPrelude.twoCases s with rfl|rfl <;> rcases EJPrelude.twoCases t with rfl|rfl
    · rfl
    · exact (ne e).elim
    · exact (ne e.symm).elim
    · rfl
  intro t
  rcases EJPrelude.twoCases t with rfl|rfl
  · exact b
  exact g

theorem forest (us : Fin n → Obj)
    (bound : ∀ i, Enters (unary B w) (raw (us i)) → Enters (raw (us i)) (unary B w))
    (clean : ∀ i, (¬ Enters (unary B w) (raw (us i))) → Clean (raw (us i)))
    (ban : ¬ Enters (SixClass.twoSides (unary B w) B B)
      (frame (unary B w) (fun i => raw (us i)))) :
    ∃ u : Mark, Same (shape w false u) (frame (unary B w) (fun i => raw (us i))) := by
  by_cases has : ∃ i, Has (raw (us i))
  · obtain ⟨i,b⟩ := has
    cases n with
    | zero => exact i.elim0
    | succ n =>
      let σ := Equiv.swap 0 i
      have eq : σ 0 = i := Equiv.swap_apply_left ..
      let xs := fun j : Fin n => raw (us (σ j.succ))
      have clear (j : Fin n) : ¬ Has (xs j) := by
        have ne : i ≠ σ j.succ := fun e => Fin.succ_ne_zero j (σ.injective (e.symm.trans eq.symm))
        exact fun h => ban (twoBlue (us:=us) ne b h)
      have move {X : Bi} (h : Same X (raw (us i))) :
          Same (frame (unary B w) (arms X xs)) (frame (unary B w) (fun j => raw (us j))) := by
        have each (j : Fin (n+1)) : Same (arms X xs j) (raw (us (σ j))) := by
          cases j using Fin.cases with
          | zero => rw [eq]; exact h
          | succ j => exact ⟨EChain.self _,EChain.self _⟩
        constructor
        · exact MixedOrder.frameEnter ⟨σ,σ.injective,fun j => (each j).1⟩ _
        apply MixedOrder.frameEnter
        refine ⟨σ.symm,σ.symm.injective,?_⟩
        intro j
        have cmp := (each (σ.symm j)).2
        rw [Equiv.apply_symm_apply] at cmp
        exact cmp
      by_cases e : Enters (unary B w) (raw (us i))
      · exact ⟨.twin xs clear,move ⟨e,bound i e⟩⟩
      exact ⟨.side xs clear _ b (clean i e),move ⟨EChain.self _,EChain.self _⟩⟩
  exact ⟨.plain (fun i => raw (us i)) (fun i h => has ⟨i,h⟩),EChain.self _,EChain.self _⟩

theorem marked (s : Setup p q a (unary B w) y) (side : p = DGoal.F ∨ p = DGoal.L)
    (hp : Free p x) (hy : Free (real (unary B y)) x)
    (high : ¬ Enters (T5.high (unary B w)) (raw x))
    (ban : ¬ Enters (SixClass.twoSides (unary B w) B B) (raw x))
    (clean : ∀ {A}, Enters A (raw x) → (¬ Enters (unary B w) A) → Clean A)
    (has : Enters (unary B w) (raw x)) :
    ∃ u : Mark, Same (shape w false u) (raw x) := by
  cases x with
  | bare => exact ⟨.root,has,s.blue⟩
  | blue T plain =>
    exact ⟨.root,has,SixClass.smallBlue s side plain hp (fun e => hy ((NativeBranches.exact ..).mp e))⟩
  | @one n xs =>
    rw [raw] at has
    rcases (constructorLaw ..).mp has with ⟨bad,_⟩|⟨i,d⟩
    · contradiction
    cases n with
    | zero => exact i.elim0
    | succ n =>
      have exactTag (j) (h : Enters (unary B w) (raw (xs j))) : Enters (raw (xs j)) (unary B w) :=
        SevenArms.direct s side (childFree hp j) (childFree hy j)
          (fun e => high (SevenArms.rise (xs:=fun k => raw (xs k)) e)) h
      obtain ⟨us,eq,sub⟩ := MixedShape.orient xs i ⟨d,exactTag i d⟩
      have bound (j) : Enters (unary B w) (raw (us j)) → Enters (raw (us j)) (unary B w) := by
        obtain ⟨k,e⟩ := sub j
        rw [e]
        exact exactTag k
      have ok (j) : (¬ Enters (unary B w) (raw (us j))) → Clean (raw (us j)) :=
        clean (into (rootChild (a:=arms (unary B w) (fun k => raw (us k))) j.succ) eq.1)
      obtain ⟨u,h⟩ := forest us bound ok (fun e => ban (into e eq.1))
      exact ⟨u,into h.1 eq.1,into eq.2 h.2⟩

private theorem split (s : Setup p q a (unary B w) y)
    (r : SixClass.Row p (real (unary B y)) (unary B w))
    (rev : E p (real (unary B a)))
    (both : ∀ {A}, Good a A → (¬ Enters (unary B w) A) → Clean A)
    (h : Seven.permit hit p (real (unary B y)) (unary B w) 0 0 T) :
    (Clean (raw (view T)) ∧ ¬ Enters (unary B w) (raw (view T))) ∨
      ∃ u : Mark, Same (shape w false u) (raw (view T)) := by
  have g := SixCode.pull rev h.1.1.1
  have clean {A : Bi} (f : Enters A (raw (view T))) : (¬ Enters (unary B w) A) → Clean A :=
    both ⟨fun e => g.1 (into e f),fun e => g.2.1 (into e f),fun e => g.2.2 (into e f)⟩
  have back := (DModel.original h.1.1.1.1).2
  by_cases has : Enters (unary B w) (raw (view T))
  · exact .inr (marked s (Fifth.ok r.follow).1
      (fun e => h.1.1.1.2 (ProfileTrees.law.trans e back))
      (fun e => h.1.1.2 (ProfileTrees.law.trans e back))
      (fun e => h.1.2 (ProfileTrees.law.trans ((NativeBranches.exact ..).mp e) back))
      (fun e => h.2 (ProfileTrees.law.trans ((NativeBranches.exact ..).mp e) back)) clean has)
  exact .inl ⟨both g has,has⟩

theorem classify (r : Shift.Order p Y w)
    (h : Seven.permit hit p Y (unary B w) 0 0 T) :
    (Clean (raw (view T)) ∧ ¬ Enters (unary B w) (raw (view T))) ∨
      ∃ u : Mark, Same (shape w false u) (raw (view T)) := by
  rcases r with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · refine split T5.chain SixClass.chains ?_ (fun g no => ⟨g,g.1,g.2.1,no⟩) h
    rw [←Patterns.realize_eq]
    exact Alphabet.fits_iff.mp (by decide +kernel)
  refine split T5.stars SixClass.stars ?_ (fun g no => ⟨⟨g.1,g.2.1,no⟩,g⟩) h
  rw [←Patterns.realize_eq]
  exact Alphabet.fits_iff.mp (by decide +kernel)

#print axioms classify
end TreeThree.ShiftClass
