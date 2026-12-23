import TreeThree.Mixed

/-! Canonicalize a marked root using the ban on the double stem.
The mixed leaf test forces a uniform colour on multiple side arms. -/
namespace TreeThree.MixedShape
open NativeBranches FundingShapes EJ
open DModel (Obj raw)
open Small (E)
open T5 (Setup frame arms pair)
open Mixed (Marked old)
open PayloadCode (Free childFree)

variable {p q : Small.Bi} {a w y z A : Bi} {x : Obj} {n : Nat}

theorem noGreen (x : Obj) (no : ¬ Enters (leaf C) (raw x)) : raw x = leaf B := by
  cases x with
  | bare => rfl
  | blue T plain => exact (no ((constructorLaw ..).mpr (.inr ⟨0,DModel.green plain⟩))).elim
  | one xs =>
    apply False.elim
    apply no
    exact (constructorLaw ..).mpr (.inl ⟨rfl,Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩)

theorem side {us : Fin n → Obj} {i j : Fin n} (ne : i ≠ j)
    (b : Has (raw (us i))) (g : Enters (leaf C) (raw (us j))) :
    Enters (SixClass.twoSides z B C) (frame z (fun k => raw (us k))) := by
  let f : Fin 2 → Fin n := fun t => if t=0 then i else j
  have inj : ∀ s t, f s=f t → s=t := by
    intro s t e
    rcases EJPrelude.twoCases s with rfl|rfl <;> rcases EJPrelude.twoCases t with rfl|rfl
    · rfl
    · exact (ne e).elim
    · exact (ne e.symm).elim
    · rfl
  apply (constructorLaw ..).mpr
  refine .inl ⟨rfl,Fin.cases 0 (fun t => (f t).succ),?_,?_⟩
  · intro s t e
    cases s using Fin.cases <;> cases t using Fin.cases
    · rfl
    · exact (Fin.succ_ne_zero _ e.symm).elim
    · exact (Fin.succ_ne_zero _ e).elim
    exact congrArg Fin.succ (inj _ _ (Fin.succ_inj.mp e))
  intro s
  cases s using Fin.cases with
  | zero => exact EChain.self _
  | succ t =>
    rcases EJPrelude.twoCases t with rfl|rfl
    · exact b
    exact g

theorem orient (xs : Fin (n+1) → Obj) (i : Fin (n+1)) (e : Same z (raw (xs i))) :
    ∃ us : Fin n → Obj, Same (frame z (fun j => raw (us j))) (graft C (fun j => raw (xs j))) ∧
      ∀ j, ∃ k, us j = xs k := by
  let σ := Equiv.swap 0 i
  refine ⟨fun j => xs (σ j.succ),?_,fun j => ⟨_,rfl⟩⟩
  apply sameAt σ (fun _ _ h => σ.injective h) σ.surjective
  intro j
  cases j using Fin.cases with
  | zero =>
    rw [show σ 0 = i from Equiv.swap_apply_left ..]
    exact e
  | succ t => exact ⟨EChain.self _,EChain.self _⟩

theorem forest (us : Fin n → Obj)
    (bound : ∀ i, Enters z (raw (us i)) → Enters (raw (us i)) z)
    (ban : ¬ Enters (SixClass.twoSides z B C) (frame z (fun i => raw (us i)))) :
    Same (pair z z) (frame z (fun i => raw (us i))) ∨
    ∃ u : Marked z, old u = frame z (fun i => raw (us i)) := by
  cases n with
  | zero =>
    right
    refine ⟨.stem,?_⟩
    exact congrArg (frame z) (funext fun i => i.elim0)
  | succ n =>
    by_cases b : ∃ i, Has (raw (us i))
    · obtain ⟨i,hb⟩ := b
      by_cases g : ∃ j, Enters (leaf C) (raw (us j))
      · obtain ⟨j,hg⟩ := g
        have one : i = j := Classical.byContradiction fun ne => ban (side (us:=us) ne hb hg)
        subst j
        have all : ∀ k, i=k := by
          intro k
          by_contra ne
          have free : ¬ Has (raw (us k)) := fun h => ban (side (us:=us) (Ne.symm ne) h hg)
          exact ban (side (us:=us) ne hb (DModel.green free))
        have len : n=0 := by
          by_contra diff
          have e := (all 0).symm.trans (all (⟨1,Nat.succ_lt_succ (Nat.pos_of_ne_zero diff)⟩ : Fin (n+1)))
          exact Nat.zero_ne_one (congrArg Fin.val e)
        subst n
        have eq : frame z (fun j => raw (us j)) = pair z (raw (us i)) :=
          congrArg (frame z) (funext fun j => congrArg (fun j => raw (us j)) (all j).symm)
        rw [eq]
        by_cases h : Enters z (raw (us i))
        · left
          apply sameAt id (fun _ _ e => e) (fun k => ⟨k,rfl⟩)
          intro k
          rcases EJPrelude.twoCases k with rfl|rfl
          · exact ⟨EChain.self _,EChain.self _⟩
          exact ⟨h,bound i h⟩
        exact .inr ⟨.both _ h hb hg,rfl⟩
      right
      refine ⟨.blue n,?_⟩
      exact congrArg (frame z) (funext fun i => (noGreen _ (fun e => g ⟨i,e⟩)).symm)
    exact .inr ⟨.green (fun i => raw (us i)) (fun i h => b ⟨i,h⟩),rfl⟩

theorem classify (s : Setup p q a (unary B w) y) (side : p = DGoal.F ∨ p = DGoal.L)
    (hp : Free p x) (hy : Free (real (unary B y)) x)
    (high : ¬ Enters (T5.high (unary B w)) (raw x))
    (ban : ¬ Enters (SixClass.twoSides (unary B w) B C) (raw x))
    (has : Enters (unary B w) (raw x)) :
    Same (pair (unary B w) (unary B w)) (raw x) ∨
    ∃ u : Marked (unary B w), Same (old u) (raw x) := by
  cases x with
  | bare => exact .inr ⟨.root,has,s.blue⟩
  | blue T plain =>
    exact .inr ⟨.root,has,SixClass.smallBlue s side plain hp (fun e => hy ((NativeBranches.exact ..).mp e))⟩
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
      obtain ⟨us,eq,sub⟩ := orient xs i ⟨d,exactTag i d⟩
      have bound (j) : Enters (unary B w) (raw (us j)) → Enters (raw (us j)) (unary B w) := by
        obtain ⟨k,e⟩ := sub j
        rw [e]
        exact exactTag k
      rcases forest us bound (fun e => ban (into e eq.1)) with h|⟨u,h⟩
      · exact .inl ⟨into h.1 eq.1,into eq.2 h.2⟩
      exact .inr ⟨u,h.symm ▸ eq⟩

#print axioms forest
#print axioms classify
end TreeThree.MixedShape
