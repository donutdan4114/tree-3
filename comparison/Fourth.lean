import TreeBounds.ForkPadding

/-! A fourth optimal one-colour game before the two-sided simulation.
This file uses the external TreeBounds library of Two Bounds for TREE(3).
The first three games leave the entire family with two singleton paths
available, so we can spend that family on another attaining play. -/
noncomputable section
namespace TreeBounds.Fourth
open TreeBounds.OrdinalTrees TreeBounds.OpeningShapes

def size : ℕ := 11 + tree 3 + tree (tree 3) + tree (tree (tree 3)) +
  tree (tree (tree (tree 3)))

/-- Largest simulation input paid for by these four games, using the
linear cost in the external variable-input theorem. -/
def funded (s : ℕ) := (1 + s - 1010410) / 2133

def limit : ℕ := funded size

private theorem roomForMore {n s : ℕ} (gain : 1000000*n < s) (base : 100000000 ≤ n) :
    n < funded s := by unfold funded; omega

theorem large : tree (tree (tree 3)) < limit := by
  refine roomForMore (s := size) ?_ Larger.triple_large
  exact (Larger.triple_room.trans_le (Larger.weak_quadratic _)).trans_le
    (Nat.le_add_left _ _)

private theorem cost {n s x : ℕ} (enough : n < funded s)
    (h : x ≤ funded s) :
    410 + 133*x + 1000*(1000 + 2*x + 10) ≤ 1 + s := by
  unfold funded at enough h
  omega

theorem affordable {x : ℕ} (h : x ≤ limit) :
    410 + 133*x + 1000*(1000 + 2*x + 10) ≤ 1 + size :=
  cost (s := size) large h

private theorem extend {left right : List (Tree 3)} (ok : Legal left)
    (fits : FitsFrom (1 + left.length) right) (bad : Bad right)
    (cross : ∀ a ∈ left, ∀ b ∈ right, ¬ Embeds a b) :
    Legal (left ++ right) :=
  ⟨(fits_append 1 left right).2 ⟨ok.1, fits⟩, List.pairwise_append.2 ⟨ok.2, bad, cross⟩⟩

/-- The last game can use any starting parameter that fits in the
remaining space. Its two fixed paths are both single vertices. -/
theorem addGame {left : List (Tree 3)} (ok : Legal left) (b : ℕ)
    (room : b + 8 ≤ 1 + left.length)
    (free : ∀ a ∈ left, ∀ v, Larger.InBlock 2 0 v → ¬ Embeds a v) :
    ∃ right : List (Tree 3), Legal (left ++ right) ∧ right.length = tree b ∧
      ∀ v ∈ right, Larger.Middle v := by
  obtain ⟨right, f, bad, eq, tag⟩ := Larger.attain 2 0 b (1 + left.length) (by omega)
  refine ⟨right, extend ok f bad ?_, eq, ?_⟩
  · intro a ha v hv
    exact free a ha v (tag v hv)
  · intro v hv
    exact Or.inr ⟨0, tag v hv⟩

theorem opening :
    ∃ xs : List (Tree 3), Legal xs ∧ xs.length = size ∧
      ∀ (hi : Set.Iio (S 0)) (lo : Set.Iio (S 3)) {p u},
        Clock p → u ∈ xs → ¬ Embeds u (carrier hi lo p).physical := by
  obtain ⟨moves, fits, bad, count, shape, clear⟩ := Larger.three_games
  let pre := Opening.firstEleven ++ moves
  have n : Opening.firstEleven.length = 11 := rfl
  have length : pre.length = 11 + moves.length := by
    unfold pre
    rw [List.length_append, n]
  have initial : Legal pre := by
    refine extend Opening.firstEleven_legal ?_ bad ?_
    · rw [n]
      exact fits
    · exact fun _ ha v hv => Larger.initial_avoids_middle ha (shape v hv)
  have free : ∀ a ∈ pre, ∀ v, Larger.InBlock 2 0 v → ¬ Embeds a v := by
    intro a ha v hv
    exact (List.mem_append.mp ha).elim
      (fun h => Larger.initial_avoids_middle h (.inr ⟨0, hv⟩))
      (fun h => clear a h v hv)
  obtain ⟨tail, ok, amount, tags⟩ :=
    addGame initial (tree (tree (tree 3))) (by omega) free
  refine ⟨pre ++ tail, ok, ?_, ?_⟩
  · rw [List.length_append, length, count, amount]
    simp only [size, Nat.add_assoc]
  · intro hi lo p u clock hu
    rcases List.mem_append.mp hu with front | last
    · rcases List.mem_append.mp front with first | middle
      · exact initial_avoids first (Or.inl (future_carrier clock))
      · exact Larger.middle_avoids_carrier (shape u middle) clock
    · exact Larger.middle_avoids_carrier (tags u last) clock

#print axioms opening
#print axioms large
#print axioms affordable
end TreeBounds.Fourth
end
