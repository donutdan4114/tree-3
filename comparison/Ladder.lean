import TreeBounds.ForkPadding

/-! Use two paths of decreasing equal length to run many weak games before
the ordinal calculation. All input conventions are from the 20 December
version of Two bounds for TREE(3). This file uses it as a dependency. -/
noncomputable section
namespace TreeBounds.Ladder
open TreeBounds.OrdinalTrees TreeBounds.OpeningShapes Larger

/-- Each row earns the next row's seed. -/
def turns : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j+1, b => tree b + turns j (tree b)

/-- The next pair of paths has j vertices apiece. The whole tree also
contains five fixed vertices and one varying side. -/
theorem rows (j b u : ℕ) (space : 6+2*j+b ≤ u) :
    ∃ xs : List (Tree 3), FitsFrom u xs ∧ Bad xs ∧ xs.length = turns j b ∧
      ∀ t ∈ xs, ∃ k < j, InBlock 2 k t := by
  induction j generalizing b u with
  | zero => exact ⟨[], trivial, List.Pairwise.nil, rfl, by simp⟩
  | succ j ih =>
    obtain ⟨row, fits, bad, len, here⟩ := attain 2 j b u (by omega)
    obtain ⟨tail, nextFits, nextBad, rest, later⟩ :=
      ih (tree b) (u+row.length) (by omega)
    refine ⟨row ++ tail, (fits_append ..).2 ⟨fits, nextFits⟩,
      List.pairwise_append.2 ⟨bad, nextBad, ?_⟩, ?_, ?_⟩
    · intro s hs t ht
      obtain ⟨k, lt, tag⟩ := later t ht
      exact longer_before_shorter lt (here s hs) tag
    · rw [List.length_append, len, rest, turns]
    · intro t ht
      rcases List.mem_append.1 ht with h|h
      · exact ⟨j, Nat.lt_succ_self j, here t h⟩
      obtain ⟨k, lt, tag⟩ := later t h
      exact ⟨k, Nat.lt_succ_of_lt lt, tag⟩

theorem middle (j : ℕ) (h : 2*j ≤ tree 3+3) :
    ∃ xs : List (Tree 3), FitsFrom 12 xs ∧ Bad xs ∧ xs.length = tree 3 + turns j 3 ∧
      ∀ t ∈ xs, Middle t := by
  obtain ⟨front, fit, ok, n, hs⟩ := attain 3 0 3 12 (by decide)
  obtain ⟨back, bf, bo, m, ht⟩ := rows j 3 (12+front.length) (by omega)
  refine ⟨front ++ back, (fits_append ..).2 ⟨fit, bf⟩,
    List.pairwise_append.2 ⟨ok, bo, ?_⟩, by rw [List.length_append, n, m], ?_⟩
  · intro s a t b
    obtain ⟨_, _, tag⟩ := ht t b
    exact four_before_three (hs s a) tag
  · intro s a
    rcases List.mem_append.1 a with p|p
    · exact Or.inl (hs s p)
    obtain ⟨k, _, tag⟩ := ht s p
    exact Or.inr ⟨k, tag⟩

def depth := (tree 3 + 3) / 2
def size := 11 + tree 3 + turns depth 3
def funded (n : ℕ) := (1 + n - 1010410) / 2133
def limit := funded size

theorem opening :
    ∃ xs : List (Tree 3), Legal xs ∧ xs.length = size ∧
      ∀ (hi : Set.Iio (S 0)) (lo : Set.Iio (S 3)) {p u},
        Clock p → u ∈ xs → ¬ Embeds u (carrier hi lo p).physical := by
  have h : 2*depth ≤ tree 3+3 := by unfold depth; omega
  obtain ⟨body, fits, ok, len, mem⟩ := middle depth h
  have eleven : Opening.firstEleven.length = 11 := rfl
  have base := Opening.firstEleven_legal
  refine ⟨Opening.firstEleven ++ body, ⟨(fits_append ..).2 ⟨base.1, ?_⟩,
    List.pairwise_append.2 ⟨base.2, ok, ?_⟩⟩, ?_, ?_⟩
  · rw [eleven]
    exact fits
  · exact fun _ hu _ hv => initial_avoids_middle hu (mem _ hv)
  · rw [List.length_append, len, eleven, size, Nat.add_assoc]
  · intro hi lo p u cp hu
    rcases List.mem_append.1 hu with a|a
    · exact initial_avoids a (.inl (future_carrier cp))
    exact middle_avoids_carrier (mem u a) cp

theorem many : 422212465065981 ≤ depth := by
  have := weak_three_lower
  unfold depth
  omega

theorem four (k b : ℕ) :
    tree (tree (tree (tree b))) ≤ turns (k+4) b := by
  simp only [turns]
  omega

private theorem compare {a s : ℕ} (big : 100000000 ≤ a) (h : 1000000 * a < s) :
    a < funded s := by unfold funded; omega

private theorem price {n a x : ℕ} (big : a < funded n) (h : x ≤ funded n) :
    410 + 133*x + 1000*(1000 + 2*x + 10) ≤ 1 + n := by
  unfold funded at big h
  omega

theorem large : tree (tree (tree 3)) < limit := by
  have eq : depth = (depth - 4) + 4 := by have := many; omega
  have paid : tree (tree (tree (tree 3))) ≤ turns depth 3 := by
    rw [eq]
    exact four (depth - 4) 3
  have more := triple_room.trans_le (weak_quadratic _)
  exact compare (s:=size) triple_large (more.trans_le (paid.trans (Nat.le_add_left _ _)))

theorem affordable {x : ℕ} (h : x ≤ limit) :
    410 + 133*x + 1000*(1000 + 2*x + 10) ≤ 1 + size :=
  price (n:=size) large h

#print axioms opening
#print axioms large
end TreeBounds.Ladder
end
