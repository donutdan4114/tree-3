import TreeThree.SecondLiftNode
import TreeThree.GuardTriplePlay

/-! Add an arbitrary list of children to one fixed root. Children
from the fixed tree contribute the same amount on both sides of
every comparison, so only the extra children need to be counted. -/
noncomputable section
namespace TreeThree.VectorTag
open TreeResearch
open ProfileTrees (E)
open RayShape (node project)
open GuardTriple (Barrier)
open SecondLift (hit hitMono)

variable {d : Nat} {f : Fin d → Tree 1} {A B W : Tree 1} {xs ys : List (Tree 1)}

def mass (xs : List (Tree 1)) := (xs.map Tree.n).sum
def hits (B : Tree 1) (xs : List (Tree 1)) := (xs.map (hit B)).sum

@[simp] theorem mass_append (xs ys : List (Tree 1)) : mass (xs ++ ys) = mass xs + mass ys := by
  simp [mass]

@[simp] theorem hits_append (B : Tree 1) (xs ys : List (Tree 1)) :
    hits B (xs ++ ys) = hits B xs + hits B ys := by
  simp [hits]

@[simp] theorem mass_replicate (n : Nat) (B : Tree 1) :
    mass (List.replicate n B) = n * B.n := by
  simp [mass,List.sum_replicate]

@[simp] theorem hits_self (B : Tree 1) (n : Nat) : hits B (List.replicate n B) = n := by
  simp [hits,List.sum_replicate,hit,ProfileTrees.law.refl]

theorem hits_zero (avoid : ∀ V ∈ xs, ¬ E B V) : hits B xs = 0 := by
  apply List.sum_eq_zero
  intro v m
  obtain ⟨V,h,rfl⟩ := List.mem_map.mp m
  simp [hit,avoid V h]

private def slots (f : Fin d → Tree 1) (xs : List (Tree 1)) : Fin (d+xs.length) → Tree 1 :=
  Fin.append f xs.get

def tag (f : Fin d → Tree 1) (xs : List (Tree 1)) : Tree 1 := node (slots f xs)

private theorem weigh (w : Tree 1 → Nat) (f : Fin d → Tree 1) (xs : List (Tree 1)) :
    ∑ i, w (slots f xs i) = (∑ i, w (f i)) + (xs.map w).sum := by
  have l : (List.map w (List.ofFn xs.get)).sum = (xs.map w).sum := by rw [List.ofFn_get]
  rw [List.map_ofFn,List.sum_ofFn] at l
  rw [Fin.sum_univ_add,←l]
  simp [slots,Function.comp_def]

theorem size (f : Fin d → Tree 1) (xs : List (Tree 1)) :
    (tag f xs).n = (node f).n + mass xs := by
  rw [tag,RayShape.total,RayShape.total,weigh Tree.n,mass,Nat.add_assoc]

private theorem base (f : Fin d → Tree 1) (xs : List (Tree 1)) :
    E (node f) (tag f xs) := by
  apply RayShape.align (Fin.castAdd xs.length) (Fin.castAdd_injective _ _)
  intro i
  simpa [slots] using ProfileTrees.law.refl (f i)

private theorem miss (eq : A.n = (node f).n) (avoid : ∀ V ∈ xs, ¬ E A V)
    (i : Fin (d+xs.length)) : ¬ E A (slots f xs i) := by
  cases i using Fin.addCases with
  | left j =>
    rw [slots,Fin.append_left]
    intro h
    have := (ProfileTrees.mono h).trans_lt (RayShape.smaller f j)
    omega
  | right j =>
    rw [slots,Fin.append_right]
    exact avoid _ (xs.get_mem j)

theorem barrier (eq : A.n = (node f).n) (avoid : ∀ V ∈ xs, ¬ E A V) :
    Barrier A (tag f xs) := by
  intro U h
  rcases project (GuardPair.dive (GuardPair.dive h)) with ⟨p,_,m⟩ | ⟨i,m⟩
  · exact miss eq avoid (p 0) (m 0)
  exact miss eq avoid i (ProfileTrees.law.trans (GuardPair.left A U) m)

/-- The target's children all avoid A, so the root cannot move.
The injection then preserves the number of children containing B
as an inequality, for every choice of B. -/
theorem counts (a : E A (node f)) (eq : A.n = (node f).n)
    (avoid : ∀ V ∈ ys, ¬ E A V) (h : E (tag f xs) (tag f ys)) (B : Tree 1) :
    hits B xs ≤ hits B ys := by
  rcases project h with ⟨p,inj,m⟩ | ⟨i,m⟩
  · let e : Fin (d+xs.length) ↪ Fin (d+ys.length) := ⟨p,inj⟩
    have count : ∑ i, hit B (slots f xs i) ≤ ∑ i, hit B (slots f ys i) := by
      apply le_trans _ (Finset.sum_le_sum_of_subset (Finset.subset_univ (Finset.univ.map e)))
      rw [Finset.sum_map]
      exact Finset.sum_le_sum (fun i _ => hitMono (m i))
    rw [weigh,weigh] at count
    exact Nat.le_of_add_le_add_left count
  exact (miss eq avoid i (ProfileTrees.law.trans
    (ProfileTrees.law.trans a (base f xs)) m)).elim

theorem last (a : E A (node f)) (eq : A.n = (node f).n) (non : xs ≠ [])
    (safe : GuardPair.Safe A W) : ¬ E (tag f xs) W := by
  intro h
  rcases safe with rfl|no
  · have le := ProfileTrees.mono h
    rw [size] at le
    cases xs with
    | nil => exact non rfl
    | cons V vs =>
      simp only [mass,List.map_cons,List.sum_cons] at le
      have := V.nonempty
      omega
  exact no (ProfileTrees.law.trans a (ProfileTrees.law.trans (base f xs) h))

#print axioms size
#print axioms barrier
#print axioms counts
#print axioms last
end TreeThree.VectorTag
end
