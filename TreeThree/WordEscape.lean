import TreeThree.WordObstruction
import TreeThree.SevenPath

/-! Decreasing the degree is possible if some outputs may contain
the elongated leaf.  This is a specialization of the path code. -/
noncomputable section
namespace TreeThree.WordObstruction
open TreeResearch
open ProfileTrees (E)
open RayShape (bush)
open StarForms (Elong)
open StarObstruction (Domain)
open SevenPath (pair split)

theorem escape {d : Nat} (hd : 3 ≤ d) : ∃ c : Tree 1 → Tree 1,
    (∀ T, Domain d T → E (bush d) (c T) ∧ (c T).n ≤ d*T.n ∧
      ¬ E (bush (d+1)) (c T) ∧ ¬ E (pair (d-2)) (c T) ∧ ¬ E (split (d-2)) (c T)) ∧
    (∀ T U, Domain d T → Domain d U → E (c T) (c U) → E T U) ∧
    ∃ T, Domain d T ∧ E (Elong d) (c T) := by
  obtain ⟨k,rfl⟩ : ∃ k, d = k+2 := ⟨d-2,by omega⟩
  obtain ⟨c,h,r⟩ := SevenPath.compile (by omega : 1 ≤ k)
  have back (T U : Tree 1) (a : Domain (k+2) T) (b : Domain (k+2) U) :
      E (c T) (c U) → E T U := r T U a.2 b.2
  have full (T : Tree 1) (a : Domain (k+2) T) : E (bush (k+2)) (c T) :=
    (h T a.2).1.mp a.1
  refine ⟨c,fun T a => ⟨full _ a,(h _ a.2).2⟩,back,?_⟩
  by_contra! miss
  obtain ⟨T,a,e⟩ := StarObstruction.obstruction (by omega : 2 ≤ k+2) c
    (fun U b => ⟨full _ b,miss _ b⟩) back
  exact (h T a.2).2.2.1 e

#print axioms escape
end TreeThree.WordObstruction
end
