import TreeThree.FullCode

/-! A common pattern for every arm of bounded degree and size. -/
noncomputable section
namespace TreeThree.FullSize
open TreeResearch
open ProfileTrees (E)
open RayShape (bush)
open FullCode (full)
variable {d i : Nat} {T : Tree 1}

theorem fit (ban : ¬ E (bush (d+1)) T) (size : T.n ≤ i) : E T (full d i) := by
  induction i generalizing T with
  | zero => have := T.nonempty; omega
  | succ i ih =>
    obtain ⟨r,f,a,b,_⟩ := RayShape.split T
    have le : r ≤ d := by
      by_contra! high
      exact ban (ProfileTrees.law.trans (RayShape.anyBush f high) b)
    apply ProfileTrees.law.trans a
    rw [full]
    apply RayShape.align (Fin.castLE le) (fun {_ _} h => Fin.ext (congrArg (Fin.val (n:=d)) h))
    intro j
    have sub := ProfileTrees.law.trans (RayShape.child f j) b
    have small := RayShape.smaller f j
    have := ProfileTrees.mono b
    exact ih (fun e => ban (ProfileTrees.law.trans e sub)) (by omega)

#print axioms fit
end TreeThree.FullSize
end
