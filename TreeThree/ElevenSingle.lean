import TreeThree.ElevenBase

/-! Once the four sides include two edges, all subsequent quadruples
are determined by one arbitrary green tree. -/
namespace TreeThree.Eleven
open TreeResearch GlobalExchange
open NativeBranches FundingShapes EJ
open Small (E)
open MarkedNext (Wide SameTree)
open T5 (arms frame)
open Greens (gs)
open Phase (Best)

variable {p Y T U V : Small.Bi} {w : Bi} {xs ys : List Small.Bi} {t n : Nat}

open MixedOrder (Fits frameEnter)
open NineQuad (edges)

theorem placeEdges {us : Fin 4 → Bi} (c : ∀ i, ¬ Has (us i)) {i j : Fin 4}
    (ne : i ≠ j) (a : 2 ≤ (us i).nodes.length) (b : 2 ≤ (us j).nodes.length) :
    Fits edges us := by
  let g := Equiv.swap (0 : Fin 4) i
  let f := Equiv.swap (g 1) j ∘ g
  have zero : g 0 = i := Equiv.swap_apply_left _ _
  have first : f 0 = i := by
    change Equiv.swap (g 1) j (g 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne (fun h => absurd (g.injective h) (by decide))
      (by rwa [zero]),zero]
  have next : f 1 = j := Equiv.swap_apply_left _ _
  refine ⟨f,(Equiv.swap _ _).injective.comp g.injective,?_⟩
  intro u
  rcases (by decide : ∀ u : Fin 4, u=0 ∨ u=1 ∨ u=2 ∨ u=3) u with rfl|rfl|rfl|rfl
  · rw [first]
    exact NineCover.greenEdge (c _) a
  · rw [next]
    exact NineCover.greenEdge (c _) b
  · exact DModel.green (c _)
  exact DModel.green (c _)

theorem singleQuad (_s : Shift.Payload w) (q : Quad w U) (free : ¬ E (real (Target w)) U) :
    ∃ A, ¬ Has A ∧ SameTree (frame (unary B w) (arms A (gs 3))) U := by
  obtain ⟨xs,clear,e⟩ := q
  have miss : ¬ Fits edges xs := fun hit =>
    free (ProfileTrees.law.trans ((NativeBranches.exact ..).mp (frameEnter hit _)) e.1)
  obtain ⟨i,h⟩ : ∃ i : Fin 4, ∀ j, j ≠ i → (xs j).nodes.length = 1 := by
    by_cases existsLarge : ∃ i, 2 ≤ (xs i).nodes.length
    · obtain ⟨i,a⟩ := existsLarge
      refine ⟨i,?_⟩
      intro j ne
      have pos := NineCover.pos (xs j)
      by_contra bad
      exact miss (placeEdges clear (Ne.symm ne) a (by omega))
    refine ⟨0,?_⟩
    intro j _
    have pos := NineCover.pos (xs j)
    have le : ¬ 2 ≤ (xs j).nodes.length := fun h => existsLarge ⟨j,h⟩
    omega
  refine ⟨xs i,clear i,ProfileTrees.law.trans ((NativeBranches.exact ..).mp
    (frameEnter (Tenth.place clear le_rfl i (EChain.self _)) _)) e.1,
    ProfileTrees.law.trans e.2 ((NativeBranches.exact ..).mp (frameEnter ?_ _))⟩
  let f := Equiv.swap i 0
  refine ⟨f,f.injective,?_⟩
  intro j
  have zero : f i = 0 := Equiv.swap_apply_left i 0
  by_cases eq : j = i
  · rw [eq,zero]
    exact EChain.self _
  have e : Enters (xs j) (leaf C) := SevenArms.rev (DModel.green (clear _)) (h j eq).symm
  cases u : f j using Fin.cases with
  | zero => exact (eq (f.injective (u.trans zero.symm))).elim
  | succ => exact e

#print axioms singleQuad
end TreeThree.Eleven
