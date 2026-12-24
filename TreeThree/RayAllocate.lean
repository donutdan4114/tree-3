import TreeThree.RayCode

/-! Transfer one vertex between two branches at constant total size.
The sum of squares distinguishes the two unordered allocations. -/
noncomputable section
namespace TreeThree.RayShape
variable {d r : Nat}

def unitAt (i j : Fin d) := if j=i then 1 else 0

theorem unitTotal (i : Fin d) : ∑ j, unitAt i j = 1 := by simp [unitAt]

theorem fill {a b : Fin d → Nat} (le : ∀ i, a i ≤ b i)
    (lo : ∑ i, a i ≤ r) (hi : r ≤ ∑ i, b i) :
    ∃ z : Fin d → Nat, (∀ i, a i ≤ z i ∧ z i ≤ b i) ∧ ∑ i, z i = r := by
  induction r,lo using Nat.le_induction with
  | base => exact ⟨a,fun i => ⟨le_rfl,le i⟩,rfl⟩
  | succ r _ ih =>
    obtain ⟨z,h,s⟩ := ih (by omega)
    have w : ∃ i, z i < b i := by
      by_contra! no
      have m := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => no i)
      omega
    obtain ⟨i,l⟩ := w
    refine ⟨fun j => z j + unitAt i j,?_,by rw [Finset.sum_add_distrib,unitTotal,s]⟩
    intro j
    by_cases e : j=i
    · subst j; simp [unitAt]; have := h i; omega
    simpa [unitAt,e] using h j

def squares (z : Fin d → Nat) := ∑ j, z j ^ 2

theorem stepSquares (z : Fin d → Nat) (i : Fin d) :
    squares (fun j => z j + unitAt i j) = squares z + (2*z i+1) := by
  have e (j) : (z j+unitAt i j)^2 = z j^2 + if j=i then (2*z i+1) else 0 := by
    by_cases h : j=i
    · subst j; simp only [unitAt,if_true]; ring
    simp [unitAt,h]
  simp [squares,e,Finset.sum_add_distrib]

theorem twoSizes (c : Fin d → Nat) {i j : Fin d} (ne : i ≠ j)
    (large : 2 ≤ c i) (pos : 1 ≤ c j) (order : c j ≤ c i)
    (lo : 2 ≤ r) (hi : r+2 ≤ ∑ k, c k) :
    ∃ x y : Fin d → Nat, (∀ k, x k ≤ c k) ∧ (∀ k, y k ≤ c k) ∧
      ∑ k, x k = r ∧ ∑ k, y k = r ∧ squares y < squares x := by
  let a (k) := if k=i then min (r-1) (c i-1) else 0
  let b (k) := if k=i then c i-1 else if k=j then min (c j-1) (c i-2) else c k
  have le (k) : a k ≤ b k := by
    by_cases h : k=i <;> simp [a,b,h]
  have l : ∑ k, a k ≤ r-1 := by simp [a]
  have u : r-1 ≤ ∑ k, b k := by
    have aux (k) : c k ≤ b k + unitAt i k + unitAt j k + unitAt j k := by
      by_cases h : k=i
      · subst k; simp [b,unitAt,ne]; omega
      by_cases g : k=j
      · subst k; simp [b,unitAt,h]; omega
      simp [b,unitAt,h,g]
    have w := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => aux k)
    simp only [Finset.sum_add_distrib,unitTotal] at w
    omega
  obtain ⟨z,h,s⟩ := fill le l u
  have x := h i
  have y := h j
  simp [a,b,ne.symm] at x y
  have less : z j < z i := by
    have hh : z i + z j ≤ ∑ k, z k := by
      have m := Finset.sum_le_sum_of_subset (f:=z) (Finset.subset_univ {i,j})
      simpa [ne] using m
    omega
  refine ⟨fun k => z k + unitAt i k,fun k => z k + unitAt j k,?_,?_,?_,?_,?_⟩
  · intro k
    have t := (h k).2
    by_cases e : k=i
    · subst k; simp [unitAt]; omega
    simp [b,e] at t
    simp [unitAt,e]
    split at t
    · subst k; omega
    exact t
  · intro k
    have t := (h k).2
    by_cases e : k=j
    · subst k; simp [unitAt]; omega
    simp [b,e] at t
    simp [unitAt,e]
    split at t
    · subst k; omega
    exact t
  · rw [Finset.sum_add_distrib,unitTotal,s]; omega
  · rw [Finset.sum_add_distrib,unitTotal,s]; omega
  · rw [stepSquares,stepSquares]; omega

#print axioms twoSizes
end TreeThree.RayShape
end
