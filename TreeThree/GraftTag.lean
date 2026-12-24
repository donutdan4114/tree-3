import TreeThree.SecondLiftNode
import TreeThree.GuardTriplePlay

/-! Graft one variable subtree and a row of leaves onto the root of a
fixed tree. Counting children which admit the variable subtree cancels
all fixed children even when the number of leaves increases. -/
noncomputable section
namespace TreeThree.GraftTag
open TreeResearch
open ProfileTrees (E)
open RayShape (node tip project)
open GuardPair (pad fork)
open SecondLift (hit hitMono)

variable {d k j : Nat} {f : Fin d → Tree 1} {A V W : Tree 1}

private def slots (f : Fin d → Tree 1) (V : Tree 1) (k : Nat) : Fin (d+1+k) → Tree 1 :=
  Fin.append (Fin.cons V f) (fun _ => tip)

def tag (f : Fin d → Tree 1) (V : Tree 1) (k : Nat) : Tree 1 := node (slots f V k)

private theorem weigh (w : Tree 1 → Nat) (f : Fin d → Tree 1) (V : Tree 1) (k : Nat) :
    ∑ i, w (slots f V k i) = w V + (∑ i, w (f i)) + k*w tip := by
  rw [Fin.sum_univ_add,Fin.sum_univ_succ]
  simp [slots]

theorem size (f : Fin d → Tree 1) (V : Tree 1) (k : Nat) :
    (tag f V k).n = (node f).n + V.n + k := by
  rw [tag,RayShape.total,RayShape.total,weigh (fun T => T.n),RayShape.tipSize]
  omega

private theorem base (f : Fin d → Tree 1) (V : Tree 1) (k : Nat) :
    E (node f) (tag f V k) := by
  apply RayShape.align (fun i => Fin.castAdd k i.succ)
  · exact (Fin.castAdd_injective _ _).comp (Fin.succ_injective _)
  intro i
  simpa [slots] using ProfileTrees.law.refl (f i)

private theorem miss (avoid : ¬ E A V) (big : 2 ≤ A.n) (eq : A.n = (node f).n)
    (i : Fin (d+1+k)) : ¬ E A (slots f V k i) := by
  cases i using Fin.addCases with
  | left i =>
    rw [slots,Fin.append_left]
    cases i using Fin.cases with
    | zero => simpa using avoid
    | succ j =>
      simp only [Fin.cons_succ]
      intro h
      have := (ProfileTrees.mono h).trans_lt (RayShape.smaller f j)
      omega
  | right i =>
    rw [slots,Fin.append_right]
    intro h
    have := ProfileTrees.mono h
    rw [RayShape.tipSize] at this
    omega

theorem barrier (avoid : ¬ E A V) (big : 2 ≤ A.n) (eq : A.n = (node f).n)
    (U : Tree 1) : ¬ E (fork A U) (pad (tag f V k)) := by
  intro h
  rcases project (GuardPair.dive (GuardPair.dive h)) with ⟨p,_,m⟩ | ⟨i,m⟩
  · exact miss avoid big eq (p 0) (m 0)
  exact miss avoid big eq i (ProfileTrees.law.trans (GuardPair.left A U) m)

/-- Count children containing the source variable. If it misses the target
variable, it misses all target tips as well, leaving a strict deficit. -/
theorem order (a : E A (node f)) (avoid : ¬ E A W) (big : 2 ≤ A.n)
    (eq : A.n = (node f).n) (h : E (tag f V k) (tag f W j)) : k ≤ j ∧ E V W := by
  rcases project h with ⟨p,inj,m⟩ | ⟨i,m⟩
  · have le := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
    refine ⟨by omega,?_⟩
    by_contra no
    have tipNo : ¬ E V tip := fun e => no (ProfileTrees.law.trans e (RayShape.tipIn W))
    let e : Fin (d+1+k) ↪ Fin (d+1+j) := ⟨p,inj⟩
    have count : ∑ i, hit V (slots f V k i) ≤ ∑ i, hit V (slots f W j i) := by
      apply le_trans _ (Finset.sum_le_sum_of_subset (Finset.subset_univ (Finset.univ.map e)))
      rw [Finset.sum_map]
      exact Finset.sum_le_sum (fun i _ => hitMono (m i))
    rw [weigh,weigh] at count
    simp [hit,no,tipNo,ProfileTrees.law.refl] at count
  exact (miss avoid big eq i (ProfileTrees.law.trans
    (ProfileTrees.law.trans a (base f V k)) m)).elim

theorem last (a : E A (node f)) (eq : A.n = (node f).n) (safe : GuardPair.Safe A W) :
    ¬ E (tag f V k) W := by
  intro h
  rcases safe with rfl|no
  · have le := ProfileTrees.mono h
    rw [size] at le
    have := V.nonempty
    omega
  exact no (ProfileTrees.law.trans a (ProfileTrees.law.trans (base f V k) h))

#print axioms size
#print axioms barrier
#print axioms order
#print axioms last
end TreeThree.GraftTag
end
