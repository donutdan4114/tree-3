import TreeThree.OpeningMark

/-! Renumber a meet tree to put its root first. The choice of addresses
does not constrain the images of roots under embeddings. -/
namespace TreeThree.OpeningRename
open TreeResearch Small Alphabet

def rename (T : Bi) (e : Equiv.Perm (V T)) : Bi where
  n := T.n
  nonempty := T.nonempty
  colour i := T.colour (e i)
  meet i j := e.symm (T.meet (e i) (e j))
  idem i := by simp [T.idem]
  comm i j := congrArg e.symm (T.comm _ _)
  assoc i j k := by simp [T.assoc]
  ancestorsLinear i j k a b := by
    have f := congrArg e a
    have g := congrArg e b
    simp only [Equiv.apply_symm_apply] at f g
    rcases T.ancestorsLinear _ _ _ f g with h|h
    · left; simp [h]
    · right; simp [h]

theorem both (T : Bi) (e : Equiv.Perm (V T)) : E T (rename T e) ∧ E (rename T e) T := by
  constructor
  · refine ⟨⟨e.symm,fun {_ _} h => e.symm.injective h,?_,?_⟩⟩
    · intro i
      exact congrArg T.colour (e.apply_symm_apply i)
    · intro i j
      change _ = e.symm (T.meet (e (e.symm i)) (e (e.symm j)))
      simp
  · exact ⟨⟨e,fun {_ _} h => e.injective h, fun _ => rfl,
      fun i j => e.apply_symm_apply (T.meet (e i) (e j))⟩⟩

theorem listed {T : Bi} {n : Nat} (size : T.n = n+1) :
    ∃ U ∈ rooted 2 n, E T U ∧ E U T := by
  let z : V T := ⟨0,T.nonempty⟩
  let e := Equiv.swap z (NativeAddresses.root T)
  have eq : e z = NativeAddresses.root T := Equiv.swap_apply_left _ _
  refine ⟨rename T e,mem_rooted _ size ?_,both T e⟩
  intro i
  change e.symm (T.meet (e z) (e i)) = z
  apply e.injective
  rw [Equiv.apply_symm_apply,eq]
  exact NativeAddresses.above T _

#print axioms listed
end TreeThree.OpeningRename
