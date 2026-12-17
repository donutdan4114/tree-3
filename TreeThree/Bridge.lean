import TreeThree.Core
import TreeThree.Bound

/-!
Turn a sequence of vectors with linearly increasing sum budgets into
homogeneous exponent vectors. The extra first coordinate holds the unused
budget. Removing it recovers the original vector exactly.
-/

namespace GeneralLex
open MonomialShadow TreeResearch

def GradedSeq (d : Nat) (xs : List (Exps k)) :=
  ∀ i : Fin xs.length, degree (xs.get i) = d + i.val

private theorem consGraded {d : Nat} {x : Exps k} {xs : List (Exps k)}
    (a : degree x = d) (b : GradedSeq (d+1) xs) : GradedSeq d (x::xs) := by
  intro i
  induction i using Fin.cases with
  | zero => exact a
  | succ i =>
    change degree (xs.get i) = d + (i.val+1)
    rw [b i]; omega

private theorem fitsOfFn {m : Nat} {x y : Exps m} (h : ∀ i, x i ≤ y i) :
    CombReplay.fits (List.ofFn x) (List.ofFn y) := by
  induction m with
  | zero => simp [CombReplay.fits]
  | succ m ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    exact ⟨h 0,ih (fun i => h i.succ)⟩

private def recover (y : Exps (m+1)) := List.ofFn (fun i : Fin m => y i.succ)

private theorem fill (m d : Nat) (x : List Nat) (dim : x.length = m) (fit : x.sum ≤ d) :
    ∃ y : Exps (m+1), degree y = d ∧ recover y = x := by
  subst m
  let y : Exps (x.length+1) := Fin.cases (motive := fun _ => Nat) (d-x.sum) x.get
  have tail : recover y = x := by
    change List.ofFn x.get = x
    simp
  refine ⟨y,?_,tail⟩
  rw [degree,List.ofFn_succ]
  change ((d-x.sum) :: recover y).sum = d
  rw [tail,List.sum_cons]; omega

private theorem padAt (m d : Nat) (xs : List (List Nat))
    (dim : ∀ x ∈ xs, x.length = m)
    (ok : Legal CombReplay.fits List.sum d xs) :
    ∃ ys : List (Exps (m+1)), GradedSeq d ys ∧
      ys.Pairwise (fun x y => ¬ ∀ i, x i ≤ y i) ∧ ys.length = xs.length ∧
      ∀ y ∈ ys, recover y ∈ xs := by
  induction xs generalizing d with
  | nil => exact ⟨[],fun i => i.elim0,.nil,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨fit,bad,rest⟩ := ok
    obtain ⟨y,deg,eq⟩ := fill m d x (dim _ (by simp)) fit
    obtain ⟨ys,gr,pw,len,mem⟩ := ih (d+1) (fun z hz => dim z (List.mem_cons_of_mem _ hz)) rest
    refine ⟨y::ys,consGraded deg gr,List.pairwise_cons.mpr ⟨?_,pw⟩,by simp [len],?_⟩
    · intro z hz le
      apply bad (recover z) (mem z hz)
      rw [← eq]
      exact fitsOfFn (fun i => le i.succ)
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|tail
      · simp [eq]
      · exact List.mem_cons_of_mem _ (mem z tail)

theorem pad (m n : Nat) (xs : List (List Nat))
    (dim : ∀ x ∈ xs, x.length = m)
    (ok : TreeResearch.Legal CombReplay.fits List.sum (n+1) xs) :
    ∃ ys : List (Exps (m+1)), GradedSeq (n+1) ys ∧
      ys.Pairwise (fun x y => ¬ ∀ i, x i ≤ y i) ∧ ys.length = xs.length := by
  obtain ⟨ys,gr,pw,len,_⟩ := padAt m (n+1) xs dim ok
  exact ⟨ys,gr,pw,len⟩

#print axioms pad
end GeneralLex
