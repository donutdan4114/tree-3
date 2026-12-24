import TreeThree.Twelve
import TreeThree.WeakTree

/-! Convert the star-starting branch from arbitrary indexed trees
on a single colour to a list of native binary trees. -/
namespace TreeThree.WeakExact
open TreeResearch GlobalExchange
open NativeBranches (real Enters)
open NativeComb (Mono compose)
open CompilerMarkers (marker)
open BinaryBudget (BinaryCode)
open GreenStem (Run path branch double)
open WeakTree (tall left right)
open GoucherRuns (weak)
variable {xs : List Mono} {X Y : Mono}

open NativeAddresses (present isomorphism)
open MultiOrder (mono)
open MarkedNext (SameTree)

theorem reflect {A B : Tree 1} (h : Enters (present A) (present B)) :
    Nonempty (Embedding A B) := by
  obtain ⟨e⟩ := (NativeBranches.exact ..).mp h
  obtain ⟨f,_⟩ := isomorphism A
  obtain ⟨_,g,_⟩ := isomorphism B
  exact ⟨g.comp (e.comp f)⟩

theorem native {us : List (Tree 1)} {t} (ok : TreeLegal t us) :
    Run t (us.map present) :=
  transfer present (fun e => reflect e) (fun A => (NativeAddresses.size A).le) ok

theorem mark {A : Tree 1} (h : SameTree StarFirst.star (mono (1 : Fin 2) A)) :
    Nonempty (Embedding A (real (marker 3 1))) := by
  obtain ⟨e⟩ := h.2
  exact ⟨⟨e.f,e.inj,fun _ => Subsingleton.elim _ _,e.infimum⟩⟩

theorem binary {A : Tree 1} {us} (ok : TreeLegal 4 (A::us))
    (h : SameTree StarFirst.star (mono (1 : Fin 2) A)) :
    ∀ X ∈ us.map present, BinaryCode X := by
  intro X m e
  obtain ⟨B,b,rfl⟩ := List.mem_map.mp m
  obtain ⟨f⟩ := mark h
  obtain ⟨g⟩ := (NativeBranches.exact ..).mp e
  obtain ⟨_,r,_⟩ := isomorphism B
  exact ok.2.1 B b ⟨r.comp (g.comp f)⟩

/-- Only the all-binary suffix starting with allowance five remains. -/
theorem reduce (upper : ∀ ys, Run 5 ys → (∀ X ∈ ys, BinaryCode X) →
    5+ys.length ≤ 844424930131964) {us : List (Tree 1)} (ok : TreeLegal 4 us) :
    us.length ≤ 844424930131960 := by
  cases us with
  | nil => decide
  | cons A us =>
    by_cases h : SameTree StarFirst.star (mono (1 : Fin 2) A)
    · have bound := upper _ (native ok.2.2) (binary ok h)
      rw [List.length_map] at bound
      rw [List.length_cons]
      omega
    exact (Twelve.weakFirst ok h).trans (by decide)

#print axioms reduce
end TreeThree.WeakExact
