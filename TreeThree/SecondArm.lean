import TreeThree.SecondLift

/-! After one forbidden triple, changing a largest arm has at most
one minimal obstruction. Occurrences are counted even if arms coincide. -/
noncomputable section
namespace TreeThree.Second
open TreeResearch GlobalExchange TrioNext TagTail
open QuadPhase (Trio Match cost Play)
open ProfileTrees (E)
open TrioMore (Pair Three pair triple)
open Profile (Ready Present Maxed)
open TagPeak (Lift)
open scoped Classical
variable {x y z w : Trio} {xs ys : List Trio} {t s b : Nat} {P : Trio → Prop}
variable {i j k : Fin 3} {A B : Tree 1}

def Top (z : Trio) (i : Fin 3) := ∀ k, (z k).n ≤ (z i).n

theorem topExists (z : Trio) : ∃ i, Top z i := by
  obtain ⟨i,_,h⟩ := Finset.exists_max_image Finset.univ (fun j => (z j).n)
    ⟨0,Finset.mem_univ _⟩
  exact ⟨i,fun j => h j (Finset.mem_univ _)⟩

theorem sumPerm (z : Trio) (p : Equiv.Perm (Fin 3)) : (∑ l, (z (p l)).n) = cost z := by
  rw [Equiv.sum_comp p (fun l => (z l).n)]
  simp [Fin.sum_univ_succ,cost,Nat.add_assoc]

open SecondLift (hit countMono)

theorem putCancel (e : Match (put z i A) (put z i B)) : E A B := by
  by_contra no
  apply (not_lt_of_ge (countMono e A))
  refine Finset.sum_lt_sum (fun l _ => ?_) ⟨i,Finset.mem_univ _,?_⟩
  · by_cases h : l=i
    · simp [put,h,hit,no,ProfileTrees.law.refl]
    simp [put,h]
  simp [put,hit,no,ProfileTrees.law.refl]

theorem putMap (z : Trio) (i : Fin 3) (e : E A B) : Match (put z i A) (put z i B) := by
  refine ⟨id,Function.injective_id,?_⟩
  intro l
  by_cases h : l=i
  · simpa [put,h] using e
  simpa [put,h] using ProfileTrees.law.refl (z l)

theorem putSelf (z : Trio) (i : Fin 3) : put z i (z i) = z := by
  funext j
  by_cases h : j=i <;> simp [put,h]

def Exposed (x z : Trio) (i j : Fin 3) :=
  ∃ p : Equiv.Perm (Fin 3), p j = i ∧ ∀ k, k ≠ j → E (x k) (z (p k))

theorem replace : Match x (put z i A) ↔ ∃ j, Exposed x z i j ∧ E (x j) A := by
  constructor
  · rintro ⟨f,inj,h⟩
    obtain ⟨j,e⟩ := Finite.surjective_of_injective inj i
    refine ⟨j,⟨Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩,e,?_⟩,?_⟩
    · intro k ne
      have neq : f k ≠ i := fun a => ne (inj (a.trans e.symm))
      simpa only [put,if_neg neq] using h k
    simpa [put,e] using h j
  rintro ⟨j,⟨p,eq,h⟩,g⟩
  refine ⟨p,p.injective,?_⟩
  intro k
  by_cases a : k=j
  · simpa [put,a,eq] using g
  have ne : p k ≠ i := fun b => a (p.injective (b.trans eq.symm))
  simpa [put,ne] using h k a

theorem exchange {p : Equiv.Perm (Fin 3)} (eq : p j = i)
    (f : ∀ l, l ≠ j → E (x l) (z (p l))) (e : E (x j) (z (p k))) : Exposed x z i k := by
  refine ⟨(Equiv.swap k j).trans p,by simp [eq],?_⟩
  intro l ne
  by_cases a : l=j
  · subst l; simpa using e
  simpa [Equiv.swap_apply_of_ne_of_ne ne a] using f l a

theorem slotSizes {p : Equiv.Perm (Fin 3)} (h : ∀ k, (x k).n ≤ (z (p k)).n)
    (lo : cost z ≤ cost x) (j : Fin 3) : (x j).n = (z (p j)).n := by
  have d : (∑ k, (x k).n) = ∑ k, (z (p k)).n := by
    apply le_antisymm (Finset.sum_le_sum (fun k _ => h k))
    rw [sumPerm]
    simpa [Fin.sum_univ_succ,cost,Nat.add_assoc] using lo
  rw [Finset.sum_eq_sum_iff_of_le (g:=fun l => (z (p l)).n) (fun k _ => h k)] at d
  exact d j (Finset.mem_univ _)

/-- At a target slot containing the chosen exposed arm, its matched
source must already contain that arm. -/
theorem occupied (top : Top z i) (price : cost z ≤ cost x + 1)
    {p : Equiv.Perm (Fin 3)} (eq : p j = i)
    (f : ∀ l, l ≠ j → E (x l) (z (p l)))
    (small : ∀ k, Exposed x z i k → (x j).n ≤ (x k).n)
    (ne : k ≠ j) (a : E (x j) (z (p k))) : E (x j) (x k) := by
  apply ProfileTrees.law.trans a
  apply reverse (f k ne)
  by_cases low : (x j).n < (z i).n
  · have h (l) : (x l).n ≤ (put z i (x j) (p l)).n := by
      by_cases c : l=j
      · simp [put,c,eq]
      have m : p l ≠ i := fun e => c (p.injective (e.trans eq.symm))
      simpa [put,m] using ProfileTrees.mono (f l c)
    have u := put_cost (x:=z) (i:=i) (A:=x j)
    have m : p k ≠ i := fun e => ne (p.injective (e.trans eq.symm))
    simpa [put,m] using slotSizes h (by omega) k
  exact le_antisymm (ProfileTrees.mono (f _ ne))
    ((top _).trans ((Nat.le_of_not_gt low).trans (small _ (exchange eq f a))))

theorem obstruction (top : Top z i) (price : cost z ≤ cost x + 1) :
    (∀ A, ¬ Match x (put z i A)) ∨
    ∃ j, Exposed x z i j ∧ ∀ A, Match x (put z i A) ↔ E (x j) A := by
  by_cases any : ∃ k, Exposed x z i k
  · have nonempty : (Finset.univ.filter (Exposed x z i)).Nonempty := by
      obtain ⟨k,e⟩ := any
      exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
    obtain ⟨j,h,minj⟩ := Finset.exists_min_image _ (fun l => (x l).n) nonempty
    have small (k) (a : Exposed x z i k) : (x j).n ≤ (x k).n :=
      minj _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩)
    have exposed := (Finset.mem_filter.mp h).2
    refine Or.inr ⟨j,exposed,fun A => ⟨?_,fun e => replace.mpr ⟨j,exposed,e⟩⟩⟩
    intro e
    obtain ⟨p,eq,f⟩ := exposed
    by_contra no
    have le := countMono e (x j)
    unfold SecondLift.count at le
    apply not_lt_of_ge le
    rw [← Equiv.sum_comp p (fun k => hit (x j) (put z i A k))]
    refine Finset.sum_lt_sum (fun k _ => ?_) ⟨j,Finset.mem_univ _,?_⟩
    · by_cases ne : k=j
      · simp [ne,put,eq,hit,no,ProfileTrees.law.refl]
      have m : p k ≠ i := fun g => ne (p.injective (g.trans eq.symm))
      by_cases a : E (x j) (z (p k))
      · simp [put,m,hit,a,occupied top price eq f small ne a]
      simp [put,m,hit,a]
    simp [put,eq,hit,no,ProfileTrees.law.refl]
  refine Or.inl (fun A e => ?_)
  obtain ⟨k,v,_⟩ := replace.mp e
  exact any ⟨k,v⟩

#print axioms putCancel
#print axioms slotSizes
#print axioms obstruction
end TreeThree.Second
end
