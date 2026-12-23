import TreeThree.TrimExact

/-! On a finite grid the old recursion obeys Pascal's recurrence.
This quantifies the excess caused by counting a pair failing both
coordinates in two different summands. -/
namespace TreeThree.Trim
open Upper

def inflate (m k : Nat) := (m+k).choose m - 1
abbrev Previous := Size inflate

private theorem pascal (m k : Nat) :
    inflate (m+1) (k+1) = inflate m (k+1) + inflate (m+1) k + 1 := by
  have a : 0 < (m+k+1).choose m := Nat.choose_pos (by omega)
  have b : 0 < (m+k+1).choose (m+1) := Nat.choose_pos (by omega)
  unfold inflate
  rw [show m+1+(k+1) = m+k+1+1 by omega,show m+(k+1) = m+k+1 by omega,
    show m+1+k = m+k+1 by omega,Nat.choose_succ_succ]
  simp only [Nat.succ_eq_add_one] at *
  omega

theorem oldStep {p k n q} (h : Previous p k) (m : q ∈ Joint.cuts p n) :
    ∃ l, Previous q l ∧ k = l+1 := by
  induction h generalizing n q with
  | empty => rw [Joint.cuts] at m; contradiction
  | unit => rw [Joint.cuts,List.mem_singleton] at m; subst q; exact ⟨0,.empty,rfl⟩
  | sum a b left right =>
    rw [Joint.cuts] at m
    rcases List.mem_append.mp m with l|r
    · obtain ⟨z,k,rfl⟩ := List.mem_map.mp l
      obtain ⟨j,t,eq⟩ := left k
      exact ⟨_,.sum t b,by omega⟩
    · obtain ⟨z,k,rfl⟩ := List.mem_map.mp r
      obtain ⟨j,t,eq⟩ := right k
      exact ⟨_,.sum a t,by omega⟩
  | prod a b left right =>
    rw [Joint.cuts] at m
    obtain ⟨_,_,m⟩ := List.mem_flatMap.mp m
    obtain ⟨x,mx,m⟩ := List.mem_flatMap.mp m
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
    obtain ⟨i,u,rfl⟩ := left mx
    obtain ⟨j,v,rfl⟩ := right my
    exact ⟨_,.sum (.prod u b) (.prod a v),pascal i j⟩

private theorem possible {p k} (h : Previous p k) (n : Nat) (pos : 0 < k) :
    ∃ q, q ∈ Joint.cuts p n := by
  induction h generalizing n with
  | empty => contradiction
  | unit => rw [Joint.cuts]; exact ⟨_,.head _⟩
  | @sum p q l r _ _ left right =>
    rw [Joint.cuts]
    by_cases t : l = 0
    · obtain ⟨y,m⟩ := right n (by omega)
      exact ⟨_,List.mem_append.mpr (.inr (List.mem_map_of_mem m))⟩
    · obtain ⟨x,m⟩ := left n (by omega)
      exact ⟨_,List.mem_append.mpr (.inl (List.mem_map_of_mem m))⟩
  | @prod p q l r _ _ left right =>
    have pl : l ≠ 0 := by intro e; simp [inflate,e] at pos
    have pr : r ≠ 0 := by intro e; simp [inflate,e] at pos
    obtain ⟨x,m⟩ := left (min 0 n) (by omega)
    obtain ⟨y,k⟩ := right (n-0) (by omega)
    rw [Joint.cuts]
    exact ⟨_,List.mem_flatMap.mpr ⟨0,List.mem_range.mpr (Nat.succ_pos _),
      List.mem_flatMap.mpr ⟨x,m,List.mem_map.mpr ⟨y,k,rfl⟩⟩⟩⟩

theorem previous {p k} (h : Previous p k) (n : Nat) : Joint.bound p n = n+k := by
  induction k using Nat.strong_induction_on generalizing p n with
  | h k ih =>
    apply Nat.le_antisymm
    · refine Joint.bound_le_iff.mpr ⟨by omega,?_⟩
      intro q m
      obtain ⟨l,h',e⟩ := oldStep h m
      rw [ih l (by omega) h']
      omega
    · by_cases z : k = 0
      · rw [z,Nat.add_zero]
        exact Joint.base _ _
      obtain ⟨q,m⟩ := possible h n (by omega)
      obtain ⟨l,h',e⟩ := oldStep h m
      have := Joint.step m
      rw [ih l (by omega) h'] at this
      omega

def tags : Nat → Code
  | 0 => .empty
  | n+1 => .sum (tags n) .unit

def grid (m k : Nat) := Code.prod (tags m) (tags k)

theorem tagCount (f : Nat → Nat → Nat) (m : Nat) : Size f (tags m) m := by
  induction m with
  | zero => exact .empty
  | succ m ih => exact .sum ih .unit

theorem gridFormula (m k n : Nat) :
    Sequence (grid m k) n (m*k) ∧ bound (grid m k) n = n + m*k ∧
    Joint.bound (grid m k) n = n + ((m+k).choose m - 1) := by
  obtain ⟨seq,eq⟩ := sharp (p:=grid m k) (.prod (tagCount _ m) (tagCount _ k)) n
  exact ⟨seq,eq,previous (.prod (tagCount _ m) (tagCount _ k)) n⟩

theorem square (n : Nat) :
    bound (grid 2 2) n = n+4 ∧ Joint.bound (grid 2 2) n = n+5 := by
  obtain ⟨_,h,g⟩ := gridFormula 2 2 n
  exact ⟨h,g⟩

/-- Already on a two-row grid, the excess is triangular. -/
theorem triangular (k n : Nat) :
    Joint.bound (grid 2 k) n = bound (grid 2 k) n + k.choose 2 := by
  obtain ⟨_,a,b⟩ := gridFormula 2 k n
  rw [a,b,Nat.add_comm 2 k,Nat.choose_succ_succ,Nat.choose_succ_succ k 1,
    Nat.choose_one_right,Nat.choose_one_right]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd] at *
  omega

theorem unbounded (excess n : Nat) :
    ∃ p, bound p n + excess ≤ Joint.bound p n := by
  refine ⟨grid 2 (excess+1),?_⟩
  rw [triangular,Nat.choose_succ_succ excess 1,Nat.choose_one_right]
  omega

#print axioms previous
#print axioms gridFormula
#print axioms triangular
#print axioms unbounded
end TreeThree.Trim
