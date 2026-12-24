import TreeThree.JointBridge

/-! An upper star must occur at the root if its unary extension
is forbidden. A nonleaf child would give the elongated star. -/
noncomputable section
namespace TreeThree.UpperStar
open TreeResearch
open ProfileTrees (E)
open RayShape (up bush)
open StarWarm (B J)
variable {k : Nat} {W : Tree 1}

theorem star (hk : 6 ≤ k) (w : E (B k) W) (y : ¬ E (J k) W)
    (u : ¬ E (up (B k)) W) :
    ∃ n : Nat, E W (bush (k+2+n)) ∧ E (bush (k+2+n)) W := by
  obtain ⟨d,f,l,r,_⟩ := RayShape.split W
  rcases RayShape.project (ProfileTrees.law.trans w l) with ⟨p,inj,_⟩|⟨i,e⟩
  · have big : k+2 ≤ d := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
    have small (i : Fin d) : (f i).n = 1 := by
      by_contra ne
      have two : 2 ≤ (f i).n := by have := (f i).nonempty; omega
      apply y
      apply ProfileTrees.law.trans ((MixedWarm.kitY hk).hit (f i) two)
      apply ProfileTrees.law.trans _ r
      have le : k+1 ≤ d := by omega
      let a := Fin.castLE le 0
      let s := Equiv.swap a i
      apply RayShape.align (s ∘ Fin.castLE le) (s.injective.comp (Fin.castLE_injective le))
      intro j
      cases j using Fin.cases with
      | zero =>
        change E (f i) (f (Equiv.swap a i a))
        rw [Equiv.swap_apply_left]
        exact ProfileTrees.law.refl _
      | succ _ => exact RayShape.tipIn _
    refine ⟨d-(k+2),?_⟩
    rw [Nat.add_sub_of_le big]
    exact ⟨ProfileTrees.law.trans l (RayShape.tiny f small).1,
      ProfileTrees.law.trans (RayShape.anyBush f le_rfl) r⟩
  exact (u (ProfileTrees.law.trans (RayShape.align (fun _ => i)
    (fun {_ _} _ => Subsingleton.elim _ _) (fun _ => e)) r)).elim

#print axioms star
end TreeThree.UpperStar
end
