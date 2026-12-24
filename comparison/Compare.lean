import Ladder
import Cascade

/-! Compare in exactly the hierarchy and tree model of the December 20
paper. Maximizing a finite interval lets us use the earlier input even
without a monotonicity result at the transfinite index. -/
noncomputable section
namespace TreeBounds.Compare
open OrdinalTrees Ladder

def oldInput := tree (tree (tree 3))
def F (x : ℕ) := Standard.F (S 3 + S 0) x
def gain (x : ℕ) := (Standard.F 6)^[F x - x + 1] 20
def step (z : ℕ) := (Standard.F 6)^[z / 2 + 1] z

def best (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => max (best f k) (f (k+1))

theorem covered (f : ℕ → ℕ) {x k : ℕ} (p : 0 < x) (h : x ≤ k) : f x ≤ best f k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [best]
    by_cases a : x ≤ k
    · exact (ih a).trans (le_max_left _ _)
    · rw [show x = k+1 by omega]
      exact le_max_right _ _

theorem attained (f : ℕ → ℕ) {k : ℕ} (p : 0 < k) :
    ∃ x, 0 < x ∧ x ≤ k ∧ best f k = f x := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [best]
    rcases le_total (best f k) (f (k+1)) with h|h
    · exact ⟨_, p, le_rfl, max_eq_right h⟩
    by_cases z : k = 0
    · subst k
      exact ⟨1, by decide, le_rfl, max_eq_right (Nat.zero_le _)⟩
    obtain ⟨x, px, le, eq⟩ := ih (Nat.pos_of_ne_zero z)
    exact ⟨x, px, Nat.le_succ_of_le le, (max_eq_left h).trans eq⟩

theorem oldPositive : 0 < oldInput :=
  lt_of_lt_of_le (by decide : 0 < 100000000) Larger.triple_large

theorem all {x : ℕ} (p : 0 < x) (h : x ≤ limit) :
    Ladder.size + gain x < TREE 3 := by
  obtain ⟨xs, ok, len, sep⟩ := opening
  have payment := affordable h
  rw [←len] at payment ⊢
  exact Cascade.strong p ok payment sep

def improved := Ladder.size + best gain limit

theorem atInput {x : ℕ} (six : 6 ≤ x) (h : x ≤ limit) :
    Ladder.size + step (F x) ≤ improved := by
  have le : step (F x) ≤ gain x := Cascade.shift (Cascade.output six)
  exact Nat.add_le_add_left (le.trans (covered gain (by omega) h)) _

theorem comparison :
    oldInput < limit ∧
    F oldInput < Standard.F 6 (F oldInput) ∧
    Standard.F 6 (F oldInput) < step (F oldInput) ∧
    Ladder.size + step (F oldInput) ≤ improved ∧ improved < TREE 3 := by
  have six : 6 ≤ oldInput := le_trans (by decide : 6 ≤ 100000000) Larger.triple_large
  have h : oldInput < limit := large
  obtain ⟨x, px, le, eq⟩ := attained gain (oldPositive.trans h)
  have pos : 0 < F oldInput := oldPositive.trans (Standard.F_grows _ oldPositive)
  refine ⟨h, Standard.F_grows 6 pos, Cascade.outruns six, atInput six h.le, ?_⟩
  unfold improved
  rw [eq]
  exact all px le

#check comparison
#print axioms comparison
#print axioms atInput
end TreeBounds.Compare
