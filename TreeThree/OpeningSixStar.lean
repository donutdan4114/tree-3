import TreeThree.SecondTen

/-! A star has exactly three possible growths by one vertex.
This module gives the upper estimate, with equality supplied by
SecondLift.triple. The arity argument also allows a moving root. -/
noncomputable section
namespace TreeThree.OpeningSix
open TreeResearch GlobalExchange TrioNext TagTail
open QuadPhase (Trio Match cost Play)
open ProfileTrees (E)
open TrioMore (Pair Three pair triple)
open Profile (Ready Present Maxed)
open TagPeak (Lift)
open scoped Classical
variable {x y z w : Trio} {xs ys : List Trio} {t s b : Nat} {P : Trio → Prop}
variable {i j k : Fin 3} {A B : Tree 1}
open SecondLift (Ext)
open RayShape (bush tip node up chain)
open Second (Top putCancel)
variable {T : Tree 1} {n : Nat}

/-- Relative to the current d leaves, a new vertex is a new unary
parent, a further root leaf, or a child of one of the d leaves. -/
theorem star (d : Nat) (big : 2 ≤ d) :
    ∃ f : Fin 3 → Tree 1, (∀ i, Ext (bush d) (f i)) ∧
      ∀ V, Ext (bush d) V → ∃ i, E (f i) V := by
  let zero : Fin d := ⟨0,by omega⟩
  let tips : Fin d → Tree 1 := fun _ => tip
  let grow := node (SecondLift.raiseChild tips zero)
  have e0 := SecondLift.upExt (bush d)
  have e1 : Ext (bush d) (bush (d+1)) :=
    ⟨RayShape.anyBush _ (by omega),by rw [RayShape.bushSize,RayShape.bushSize,Nat.add_assoc]⟩
  have e2 : Ext (bush d) grow := SecondLift.raised tips zero
  refine ⟨![up (bush d),bush (d+1),grow],?_,?_⟩
  · intro i
    rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl|rfl|rfl
    · exact e0
    · exact e1
    exact e2
  intro V v
  obtain ⟨k,f,l,r,sz⟩ := RayShape.split V
  rcases RayShape.project (ProfileTrees.law.trans v.1 l) with ⟨p,inj,_⟩|⟨i,sub⟩
  · have le : d ≤ k := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
    rcases lt_or_eq_of_le le with h|h
    · exact ⟨1,ProfileTrees.law.trans (RayShape.anyBush f h) r⟩
    subst k
    have someBig : ∃ i, 2 ≤ (f i).n := by
      by_contra! all
      have bound : ∑ i, (f i).n ≤ ∑ _ : Fin d, 1 :=
        Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (all i)
      simp at bound
      have size := v.2
      rw [RayShape.total] at sz
      rw [RayShape.bushSize] at size
      omega
    obtain ⟨i,h⟩ := someBig
    refine ⟨2,ProfileTrees.law.trans ?_ r⟩
    change E grow (node f)
    apply RayShape.align (Equiv.swap zero i) (Equiv.swap zero i).injective
    intro j
    by_cases a : j = zero
    · subst j
      simp only [SecondLift.raiseChild,if_true,Equiv.swap_apply_left,tips]
      exact RayShape.edge h
    simp only [SecondLift.raiseChild,if_neg a,tips]
    exact RayShape.tipIn _
  refine ⟨0,ProfileTrees.law.trans ?_ r⟩
  change E (up (bush d)) (node f)
  exact RayShape.align (fun _ => i) (fun {_ _} _ => Subsingleton.elim _ _) (fun _ => sub)

/-- Three mutually different extensions of any eligible arm. -/
theorem choices (big : 3 ≤ T.n) :
    ∃ f : Fin 3 → Tree 1, (∀ i, Ext T (f i)) ∧
      ∀ i j, E (f i) (f j) → i = j := by
  obtain ⟨A,B,C,a,b,c,ab,ac,bc⟩ := SecondLift.triple big
  have ba : ¬ E B A := fun e => ab (reverse e (b.2.trans a.2.symm))
  have ca : ¬ E C A := fun e => ac (reverse e (c.2.trans a.2.symm))
  have cb : ¬ E C B := fun e => bc (reverse e (c.2.trans b.2.symm))
  refine ⟨![A,B,C],?_,?_⟩
  · intro i
    rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl|rfl|rfl
    · exact a
    · exact b
    exact c
  intro i j e
  rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl|rfl|rfl <;>
    rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j with rfl|rfl|rfl <;>
    first | rfl | exact (ab e).elim |
    exact (ac e).elim | exact (ba e).elim | exact (bc e).elim | exact (ca e).elim |
    exact (cb e).elim

#print axioms star
#print axioms choices
end TreeThree.OpeningSix
end
