import TreeThree.SecondLift

/-! Auxiliary one-tree constructions. A root with at least two branches
can grow a shortest child while keeping all children two vertices smaller
than the original tree. A new leaf at the root allows a new embedding
only when every root slot, including the new leaf, must be used. -/
noncomputable section
namespace TreeThree.SecondLift
open TreeResearch RayShape
open ProfileTrees (E)
variable {d e : Nat} {f : Fin d → Tree 1} {g : Fin e → Tree 1}
variable {T B C : Tree 1}

def Ext (T B : Tree 1) : Prop := E T B ∧ B.n = T.n + 1

def extra (f : Fin d → Tree 1) : Fin (d+1) → Tree 1 := Fin.cons tip f

theorem extraExt (f : Fin d → Tree 1) : Ext (node f) (node (extra f)) := by
  constructor
  · apply align Fin.succ (fun {_ _} h => Fin.succ_injective _ h)
    intro i
    simpa [extra] using ProfileTrees.law.refl (f i)
  rw [total,total,Fin.sum_univ_succ]
  simp [extra]
  omega

theorem upExt (T : Tree 1) : Ext T (up T) := ⟨upIn _,by rw [upSize]; omega⟩

theorem upCancel (h : E (up B) (up C)) : E B C := by
  rcases project h with ⟨_,_,s⟩|⟨_,k⟩
  · exact s 0
  exact ProfileTrees.law.trans (upIn _) k

theorem branchDive (big : 2 ≤ d) (h : E (node f) (up B)) : E (node f) B := by
  rcases project h with ⟨p,inj,_⟩|⟨_,k⟩
  · have := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
    omega
  exact k

theorem degreeDistinct (h : d < e) (eq : (node f).n = (node g).n) : ¬ E (node f) (node g) := by
  intro le
  have := arity (TrioNext.reverse le eq) eq.le
  omega

theorem positive (h : 2 ≤ (node f).n) : 1 ≤ d := by
  cases d with
  | zero => simp [total] at h
  | succ _ => omega

/-- A non-redundant use of the new leaf forces a strict increase in arity. -/
theorem extraDegree (no : ¬ E (node g) (node f)) (sub : E (node g) (node (extra f))) :
    d < e := by
  rcases project sub with ⟨p,inj,fit⟩|⟨j,k⟩
  · have used : Function.Surjective p := by
      intro slot
      by_contra bad
      have off (i) : p i ≠ slot := fun h => bad ⟨i,h⟩
      cases slot using Fin.cases with
      | zero =>
        let q (i : Fin e) : Fin d := (p i).pred (off i)
        have eq (i) : (q i).succ = p i := Fin.succ_pred _ _
        apply no
        apply align q
        · intro i j h
          exact inj ((eq i).symm.trans ((congrArg Fin.succ h).trans (eq j)))
        intro i
        have le := fit i
        rw [←eq i] at le
        simpa [extra] using le
      | succ j =>
        let r : Fin (d+1) → Fin d := Fin.cases j id
        have cancel {u v : Fin (d+1)} (a : u ≠ j.succ) (b : v ≠ j.succ)
            (eq : r u = r v) : u=v := by
          cases u using Fin.cases <;> cases v using Fin.cases <;> simp [r] at *
          all_goals first | exact eq | exact (a eq).elim | exact (b eq.symm).elim
        have each (u : Fin (d+1)) : E (extra f u) (f (r u)) := by
          cases u using Fin.cases with
          | zero => exact tipIn _
          | succ k => simpa [r,extra] using ProfileTrees.law.refl (f k)
        exact no (align (fun i => r (p i)) (fun {i l} h => inj (cancel (off i) (off l) h))
          (fun i => ProfileTrees.law.trans (fit i) (each _)))
    have := Fintype.card_le_of_surjective p used
    simp at this
    omega
  cases j using Fin.cases with
  | zero => exact (no (ProfileTrees.law.trans k (tipIn _))).elim
  | succ j =>
    exact (no (ProfileTrees.law.trans (by simpa [extra] using k : E (node g) (f j))
      (child _ _))).elim

def raiseChild (f : Fin d → Tree 1) (i j : Fin d) := if j=i then up (f j) else f j

theorem raised (f : Fin d → Tree 1) (i : Fin d) :
    Ext (node f) (node (raiseChild f i)) := by
  constructor
  · apply align id Function.injective_id
    intro j
    simp only [id,raiseChild]
    split
    · exact upIn _
    exact ProfileTrees.law.refl _
  have more (j : Fin d) : (raiseChild f i j).n = (f j).n + if j=i then 1 else 0 := by
    by_cases h : j=i <;> simp [raiseChild,h,Nat.add_comm]
  rw [total,total]
  simp only [more,Finset.sum_add_distrib]
  simp [Nat.add_assoc]

theorem other (many : 2 ≤ d) (i : Fin d) : ∃ j, i ≠ j := by
  let a : Fin d := ⟨0,by omega⟩
  let b : Fin d := ⟨1,by omega⟩
  by_cases p : i=a
  · exact ⟨b,fun q => by have := congrArg Fin.val (p.symm.trans q); simp [a,b] at this⟩
  exact ⟨a,p⟩

theorem twoSizes {i j : Fin d} (h : i ≠ j) :
    (f i).n + (f j).n + 1 ≤ (node f).n := by
  have z : ∑ k ∈ ({i,j} : Finset (Fin d)), (f k).n ≤ ∑ k, (f k).n :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  simp [h] at z
  rw [total]
  omega

theorem shortGrowth (many : 2 ≤ d) (big : 4 ≤ (node f).n) :
    ∃ h : Fin d → Tree 1, Ext (node f) (node h) ∧ (∀ i, (h i).n+2 ≤ (node f).n) := by
  obtain ⟨i,_,small⟩ := Finset.exists_min_image Finset.univ (fun j => (f j).n)
    ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  refine ⟨raiseChild f i,raised f i,?_⟩
  intro j
  obtain ⟨k,ne⟩ := other many j
  have both := twoSizes (f:=f) ne
  have pos := (f k).nonempty
  by_cases eq : j=i
  · subst j
    have least := small k (Finset.mem_univ _)
    simp [raiseChild]
    omega
  simp [raiseChild,eq]
  omega

theorem shortDegree (posSize : 2 ≤ (node g).n) (small : ∀ i, (f i).n+2 ≤ (node g).n)
    (sub : E (node g) (node f)) : 2 ≤ e ∧ e ≤ d := by
  rcases project sub with ⟨p,inj,fit⟩|⟨j,k⟩
  · refine ⟨?_,NativeChildren.finiteInjection p (fun _ _ => @inj _ _)⟩
    by_contra! lt
    cases e with
    | zero => simp [total] at posSize
    | succ e =>
      have : e=0 := by omega
      subst e
      have := ProfileTrees.mono (fit 0)
      have n := small (p 0)
      rw [degOne,upSize] at n
      omega
  have := ProfileTrees.mono k
  have q := small j
  omega

#print axioms extraDegree
#print axioms shortGrowth
#print axioms shortDegree
end TreeThree.SecondLift
end
