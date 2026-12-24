import TreeThree.StarChoice

/-! Named representatives of the three extensions in OpeningSix.star. -/
noncomputable section
namespace TreeThree.StarForms
open TreeResearch
open ProfileTrees (E)
open RayShape (bush up chain bushSize)
variable {d : Nat} {T : Tree 1}

def Elong (d : Nat) := StarWarm.graft (d-1) (chain 1)

theorem elongatedSize (big : 2 ≤ d) : (Elong d).n = (bush d).n+1 := by
  rw [Elong,StarWarm.price,RayShape.chainSize,bushSize]
  omega

theorem classify (big : 2 ≤ d) (h : E (bush d) T) (size : T.n = (bush d).n+1) :
    E T (bush (d+1)) ∨ E T (up (bush d)) ∨ E T (Elong d) := by
  obtain ⟨k,f,l,r,s⟩ := RayShape.split T
  rcases RayShape.project (ProfileTrees.law.trans h l) with ⟨p,inj,_⟩|⟨i,sub⟩
  · have le : d ≤ k := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
    rcases lt_or_eq_of_le le with lt|eq
    · exact .inl (TrioNext.reverse (ProfileTrees.law.trans (RayShape.anyBush f lt) r)
        (by rw [size,bushSize,bushSize]; omega))
    subst k
    refine .inr (.inr (TrioNext.reverse ?_ ((elongatedSize big).trans size.symm)))
    have large : ∃ i, 2 ≤ (f i).n := by
      by_contra! small
      have bound : ∑ i, (f i).n ≤ ∑ _ : Fin d, 1 :=
        Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (small i)
      simp at bound
      rw [RayShape.total] at s
      rw [bushSize] at size
      omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
    obtain ⟨i,a⟩ := large
    apply ProfileTrees.law.trans _ r
    apply RayShape.align (Equiv.swap 0 i) (Equiv.swap 0 i).injective
    intro u
    cases u using Fin.cases with
    | zero =>
      rw [Equiv.swap_apply_left]
      exact RayShape.edge a
    | succ _ => exact RayShape.tipIn _
  have above : E (up (bush d)) T :=
    ProfileTrees.law.trans (RayShape.align (fun _ => i)
      (fun {_ _} _ => Subsingleton.elim _ _) (fun _ => sub)) r
  exact .inr (.inl (TrioNext.reverse above (by rw [RayShape.upSize,size,Nat.add_comm])))

#print axioms elongatedSize
#print axioms classify
end TreeThree.StarForms
end
