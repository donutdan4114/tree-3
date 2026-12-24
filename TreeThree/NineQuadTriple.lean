import TreeThree.NineQuadTripleBase

/-! Only the unshifted minimum path can gain a new target.
Redirect it to the target minimum and give that minimum's former
source the newly vacated target. -/
namespace TreeThree.NineQuad
open NativeBranches FundingShapes EJ
open MixedOrder (Fits)

variable {xs ys : Fin 3 → Bi} {i j : Fin 3}

private theorem ordinary (ne : i ≠ least xs)
    (e : Enters (triple xs i) (triple ys j)) : Enters (xs i) (ys j) := by
  conv at e => rhs; rw [triple]
  split at e
  next h =>
    have line := h.2.up.down (into (tripleUp xs i) e)
    rw [triple,if_pos ⟨ne,line⟩] at e
    exact GreensOrder.cancelUnary e
  exact into (tripleUp xs i) e

theorem tripleOrder (c : ∀ i, ¬ Has (xs i)) (d : ∀ j, ¬ Has (ys j))
    (f : Fits (triple xs) (triple ys)) : Fits xs ys := by
  obtain ⟨a,inj,sub⟩ := f
  by_cases ok : Enters (xs (least xs)) (ys (a (least xs)))
  · refine ⟨a,inj,fun i => ?_⟩
    by_cases eq : i = least xs
    · exact eq.symm ▸ ok
    exact ordinary eq (sub i)
  have shifted : a (least xs) ≠ least ys ∧ Straight (ys (a (least xs))) := by
    by_contra no
    have hit := sub (least xs)
    rw [tripleKeep,triple,if_neg no] at hit
    exact ok hit
  obtain ⟨k,hk⟩ := Finite.surjective_of_injective inj (least ys)
  have upper := leastInto d shifted.2
  have middle : Enters (xs k) (ys (least ys)) := by
    have hit := sub k
    rw [hk,tripleKeep] at hit
    exact into (tripleUp _ _) hit
  have lower := leastInto c (shifted.2.down (into middle upper))
  let swap := Equiv.swap (least xs) k
  refine ⟨a ∘ swap,inj.comp swap.injective,fun i => ?_⟩
  simp only [Function.comp_apply,swap]
  by_cases first : i = least xs
  · rw [first,Equiv.swap_apply_left,hk]
    exact into lower middle
  by_cases other : i = k
  · rw [other,Equiv.swap_apply_right]
    exact into middle upper
  rw [Equiv.swap_apply_of_ne_of_ne first other]
  exact ordinary first (sub i)

#print axioms tripleOrder
end TreeThree.NineQuad
