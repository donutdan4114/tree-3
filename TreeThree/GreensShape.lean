import TreeThree.Greens

/-! With two green leaves forbidden, at most one arm besides z
contains green. Use that arm as the distinguished side, if it exists. -/
namespace TreeThree.GreensShape
open NativeBranches FundingShapes EJ
open DModel (Obj raw)
open Small (E)
open T5 (Setup frame arms pair)
open Greens (Marked old bs)
open PayloadCode (Free childFree)

variable {p q : Small.Bi} {a w y z A : Bi} {x : Obj} {n : Nat}

theorem side {us : Fin n → Obj} {i j : Fin n} (ne : i ≠ j)
    (b : Enters (leaf C) (raw (us i))) (g : Enters (leaf C) (raw (us j))) :
    Enters (SixClass.twoSides z C C) (frame z (fun k => raw (us k))) := by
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
    (bound : ∀ i, Enters z (raw (us i)) → Enters (raw (us i)) z)
    (ban : ¬ Enters (SixClass.twoSides z C C) (frame z (fun i => raw (us i)))) :
    ∃ u : Marked z, Same (old u) (frame z (fun i => raw (us i))) := by
  by_cases has : ∃ i, Enters (leaf C) (raw (us i))
  · obtain ⟨i,g⟩ := has
    cases n with
    | zero => exact i.elim0
    | succ n =>
      refine ⟨.side n _ g (bound i),?_⟩
      let σ := Equiv.swap 0 i
      have eq : σ 0 = i := Equiv.swap_apply_left ..
      have a : ∀ j : Fin (n+1), arms (raw (us i)) (bs n) j = raw (us (σ j)) := by
        intro j
        cases j using Fin.cases with
        | zero => rw [eq]; rfl
        | succ j =>
          have ne : i ≠ σ j.succ := fun e => Fin.succ_ne_zero j (σ.injective (e.symm.trans eq.symm))
          exact (MixedShape.noGreen _ (fun h => ban (side (us:=us) ne g h))).symm
      constructor
      · apply MixedOrder.frameEnter
        exact ⟨σ,σ.injective,fun j => (a j).symm ▸ EChain.self _⟩
      apply MixedOrder.frameEnter
      refine ⟨σ.symm,σ.symm.injective,?_⟩
      intro j
      change Enters (raw (us j)) (arms (raw (us i)) (bs n) (σ.symm j))
      rw [a,Equiv.apply_symm_apply]
      exact EChain.self _
  have eq : old (Marked.bare (z:=z) n) = frame z (fun i => raw (us i)) :=
    congrArg (frame z) (funext fun j => (MixedShape.noGreen _ (fun g => has ⟨j,g⟩)).symm)
  exact ⟨.bare n,eq.symm ▸ ⟨EChain.self _,EChain.self _⟩⟩

theorem classify (s : Setup p q a (unary B w) y) (side : p = DGoal.F ∨ p = DGoal.L)
    (hp : Free p x) (hy : Free (real (unary B y)) x)
    (high : ¬ Enters (T5.high (unary B w)) (raw x))
    (ban : ¬ Enters (SixClass.twoSides (unary B w) C C) (raw x))
    (has : Enters (unary B w) (raw x)) :
    ∃ u : Marked (unary B w), Same (old u) (raw x) := by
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
      obtain ⟨u,h⟩ := forest us bound (fun e => ban (into e eq.1))
      exact ⟨u,into h.1 eq.1,into eq.2 h.2⟩

#print axioms forest
#print axioms classify
end TreeThree.GreensShape
