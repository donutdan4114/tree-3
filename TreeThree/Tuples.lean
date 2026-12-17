import TreeThree.Macaulay
import TreeThree.Bridge
import TreeThree.Compare
import TreeThree.Greedy

/-!
Sharp bound for bad sequences of m-tuples of natural numbers with
coordinate sum at most n+1+i at index i. No additional order on the
coordinates is required. The convention includes dimension zero.
-/
namespace GeneralLex
open MonomialShadow TreeResearch TreeThree.Bound

private theorem graded_of_get {k d : ℕ} {xs : List (Exps k)} (h : GradedSeq d xs) :
    Graded d xs := by
  induction xs generalizing d with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨h ⟨0,Nat.zero_lt_succ _⟩,ih (d:=d+1) ?_⟩
    intro i
    have e := h i.succ
    change degree (xs.get i) = d + (i.val + 1) at e
    omega

private theorem asLists {k d : ℕ} {xs : List (Exps k)} (h : Graded d xs)
    (pw : xs.Pairwise (fun x y => List.ofFn y < List.ofFn x)) :
    Legal (fun x y : List Nat => x ≤ y) List.sum d (xs.map List.ofFn) ∧
    ∀ i : Fin (xs.map List.ofFn).length, ((xs.map List.ofFn).get i).sum = d + i.val := by
  induction xs generalizing d with
  | nil => exact ⟨trivial,fun i => i.elim0⟩
  | cons x xs ih =>
    obtain ⟨hx,tail⟩ := h
    obtain ⟨desc,rest⟩ := List.pairwise_cons.mp pw
    obtain ⟨ok,grade⟩ := ih tail rest
    rw [List.map_cons]
    refine ⟨⟨hx.le,?_,ok⟩,?_⟩
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      exact not_le.mpr (desc z hz)
    · intro i
      induction i using Fin.cases with
      | zero => exact hx
      | succ i =>
        change ((xs.map List.ofFn).get i).sum = d + (i.val+1)
        rw [grade]; omega

/-- The upper bound corresponding to the explicit lower bound in Bound.vectors. -/
theorem sharp (m n : Nat) (xs : List (List Nat)) (dim : ∀ x ∈ xs, x.length = m)
    (ok : TreeResearch.Legal CombReplay.fits List.sum (n+1) xs) :
    n+1+xs.length ≤ ack (m+1) n := by
  obtain ⟨ys,g,bad,len⟩ := pad m n xs dim ok
  obtain ⟨zs,h,pw,lz⟩ := compare (macaulay m) (graded_of_get g) bad
  obtain ⟨legal,graded⟩ := asLists h pw
  have bound := TupleGreedy.homogeneous m n (zs.map List.ofFn) (by
    intro z hz
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
    exact List.length_ofFn) legal graded
  rw [List.length_map,lz,len] at bound
  exact bound

/-- Exact terminal budget, with both the attaining list and the universal bound. -/
theorem tupleEndpoint (m n : Nat) :
    (∃ xs : List (List Nat), (∀ x ∈ xs, x.length = m) ∧
       Legal CombReplay.fits List.sum (n+1) xs ∧ n+1+xs.length = ack (m+1) n) ∧
    (∀ xs : List (List Nat), (∀ x ∈ xs, x.length = m) →
       Legal CombReplay.fits List.sum (n+1) xs → n+1+xs.length ≤ ack (m+1) n) := by
  obtain ⟨xs,h,d,l⟩ := vectors m n
  exact ⟨⟨xs,d,h,l⟩,sharp m n⟩

#print axioms tupleEndpoint
end GeneralLex
