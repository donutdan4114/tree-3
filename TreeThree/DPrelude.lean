import TreeThree.DGoal
import TreeThree.DPreludeFront

/-! The common preliminary sequence in AfterD, following turn four.
The only explicit finite embedding tests are on four-vertex trees. -/
namespace TreeThree.DPrelude
open TreeResearch NativeBranches EJPrelude
open Small (E)
open DGoal (Eligible F L)

private theorem forkEq : E (real blocker) F := by
  rw [←Patterns.realize_eq]
  exact Alphabet.fits_iff.mp (by decide +kernel)

private theorem chainEq : E L (real (M 2)) := by
  rw [←Patterns.realize_eq]
  exact Alphabet.fits_iff.mp (by decide +kernel)

theorem ready : ∃ xs : List Small.Bi, TreeLegal 5 xs ∧ xs.length = 126 ∧
    ∀ T∈xs, Eligible F T ∧ E L T := by
  obtain ⟨xs,ok,len,form⟩ := raw
  have legal : TreeLegal 5 (xs.map real) :=
    transfer real (fun e => (NativeBranches.exact ..).mpr e) (fun _ => Nat.le_refl _) ok
  refine ⟨_,legal,by rwa [List.length_map],?_⟩
  intro T h
  obtain ⟨X,m,rfl⟩ := List.mem_map.mp h
  obtain ⟨eligible,avoid,into⟩ := form X m
  refine ⟨⟨eligible,?_⟩,?_⟩
  · obtain ⟨a⟩ := forkEq
    rintro ⟨b⟩
    exact avoid ((NativeBranches.exact ..).mpr ⟨b.comp a⟩)
  obtain ⟨a⟩ := chainEq
  obtain ⟨b⟩ := (NativeBranches.exact ..).mp into
  exact ⟨b.comp a⟩

#print axioms ready
end TreeThree.DPrelude
