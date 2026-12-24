import TreeThree.RayShape

/-! A new parent and an extra leaf at the old root are two extensions.
Apart from trees that already embed in the original, they share no
predecessors of size at least three. -/
noncomputable section
namespace TreeThree.RayShape
open TreeResearch
open ProfileTrees (E)
variable {d : Nat} {T Y : Tree 1}

private def more (f : Fin d → Tree 1) : Fin (d+1) → Tree 1 := Fin.cons tip f

private theorem extra (f : Fin d → Tree 1) : (node (more f)).n = (node f).n+1 := by
  rw [total,total,Fin.sum_univ_succ]
  simp [more]
  omega

private theorem old (f : Fin d → Tree 1) : E (node f) (node (more f)) := by
  apply align Fin.succ (fun {_ _} h => Fin.succ_injective _ h)
  intro i
  simpa [more] using ProfileTrees.law.refl (f i)

private theorem shared (f : Fin d → Tree 1) (back : E (node f) T)
    (large : 3 ≤ Y.n) (a : E Y (up T)) (b : E Y (node (more f))) : E Y T := by
  obtain ⟨e,g,l,r,s⟩ := split Y
  rcases project (ProfileTrees.law.trans r a) with ⟨p,inj,_⟩ | ⟨_,h⟩
  · have few : e ≤ 1 := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
    have eq : e = 1 := by
      cases e with
      | zero => simp [total] at s; omega
      | succ e => omega
    subst e
    rcases project (ProfileTrees.law.trans r b) with ⟨q,_,sub⟩ | ⟨j,u⟩
    · have branch : ∃ i, E (g 0) (f i) := by
        have h := sub 0
        generalize q 0 = j at h
        cases j using Fin.cases with
        | zero =>
          have small := ProfileTrees.mono h
          simp [more] at small
          rw [degOne,upSize] at s
          omega
        | succ i => exact ⟨i,by simpa [more] using h⟩
      obtain ⟨i,h⟩ := branch
      apply ProfileTrees.law.trans l
      apply ProfileTrees.law.trans _ back
      exact align (fun _ => i) (fun {_ _} _ => Subsingleton.elim _ _)
        (fun j => by rw [show j = 0 from Subsingleton.elim _ _]; exact h)
    · apply ProfileTrees.law.trans l
      cases j using Fin.cases with
      | zero =>
        have small := ProfileTrees.mono u
        simp [more] at small
        omega
      | succ i =>
        exact ProfileTrees.law.trans (by simpa [more] using u : E (node g) (f i))
          (ProfileTrees.law.trans (child f i) back)
  · exact ProfileTrees.law.trans l h

theorem separate {T : Tree 1} (h : 3 ≤ T.n) :
    ∃ A B : Tree 1, A.n = T.n+1 ∧ B.n = T.n+1 ∧ E T A ∧ E T B ∧ ¬ E A B ∧
      ∀ Y : Tree 1, Y.n = T.n → E Y A → E Y B → E Y T := by
  obtain ⟨d,f,l,r,s⟩ := split T
  have extraSize : (node (more f)).n = T.n+1 := by rw [extra,s]
  refine ⟨up T,node (more f),by rw [upSize]; omega,extraSize,upIn _,ProfileTrees.law.trans l (old f),
    ?_,fun _ eq a b => shared f r (by omega) a b⟩
  intro bad
  have b := shared f r (Y:=up T) (by rw [upSize]; omega) (ProfileTrees.law.refl _) bad
  have le := ProfileTrees.mono b
  rw [upSize] at le
  omega

#print axioms separate
end TreeThree.RayShape
end
