import TreeBounds.VariableRun

/-!
A legal prefix carried through the stack computation.

The invariant is forward. At each state we own an actual legal history
and can still play all codes at or below the current rank. The last
clock is counted at its full level-six guarantee.
-/
noncomputable section
namespace TreeBounds.Surplus
open OrdinalTrees Larger
open Grade (resource)

private def Free (xs : List (Tree 3)) (s : State) : Prop :=
  ∀ {v : State} (h : Seen v), stackRank v.1 ≤ stackRank s.1 →
    ∀ {u y}, u ∈ xs → encodes h y → ¬ Embeds u y

private def Ready (n : ℕ) (s : State) : Prop :=
  ∃ (h : Seen s) (xs : List (Tree 3)),
    n ≤ xs.length ∧ Legal xs ∧ needed h ≤ 1 + xs.length ∧ Free xs s

private theorem ordered {s t : State} {a : Seen s} {b : Seen t}
    {u v : Tree 3} (hu : encodes a u) (hv : encodes b v) (e : Embeds u v) :
    stackRank s.1 ≤ stackRank t.1 := by
  rcases hu with ⟨p, _, rfl⟩
  rcases hv with ⟨q, k, rfl⟩
  have key := (physical_carrier k e).left
  unfold Larger.high low at key
  simpa only [Ordinal.div_add_mod] using key

/-- The next legal segment has fixed registers and a variable clock. -/
private theorem extend {s : State} (h : Seen s) {xs : List (Tree 3)}
    (hx : Legal xs) (pay : needed h ≤ 1 + xs.length) (ok : Free xs s) :
    ∃ ys : List (Tree 3), Legal (xs ++ ys) ∧
      F 6 (resource s) < ys.length ∧ ∀ u ∈ ys, encodes h u := by
  obtain ⟨ys, fits, bad, codes, big⟩ :=
    DigitClock.FixedRegisters.block (Larger.high h) (low s) (Larger.resource_valid h).1 pay
  refine ⟨ys, ⟨?_, ?_⟩, big, codes⟩
  · exact (fits_append 1 xs ys).2 ⟨hx.1, fits⟩
  · apply List.pairwise_append.2
    exact ⟨hx.2, bad, fun _ hu v hv => ok h le_rfl hu (codes v hv)⟩

private theorem advance {n : ℕ} {s t : State} (step : Standard.Move s t)
    (r : Ready n s) : Ready n t := by
  obtain ⟨seen, xs, prior, legal, paid, safe⟩ := r
  obtain ⟨ys, joined, big, codes⟩ := extend seen legal paid safe
  refine ⟨seen.tail step, xs ++ ys, ?_, joined, ?_, ?_⟩
  · exact prior.trans (by simp)
  · have hp : 1000 ≤ resource s := (Larger.resource_valid seen).1
    have lim : F 5 (resource s) ≤ F 6 (resource s) := by
      simpa using finite_level_index (show 0 < resource s by omega) (by decide : 5 ≤ 6)
    have cost : needed (seen.tail step) ≤ NormalizationBudget.allowance (resource s) :=
      Larger.lower_instruction_budget seen step
    have enough := (cost.trans_lt (NormalizationBudget.allowance_lt_five hp)).trans_le lim
    exact (enough.trans big).le.trans (by rw [List.length_append]; omega)
  · intro v h smaller u y member hy e
    have lt := smaller.trans_lt step.decreases
    rcases List.mem_append.1 member with left | right
    · exact safe h lt.le left hy e
    · exact (not_le_of_gt lt) (ordered (codes u right) hy e)

private theorem terminal {n z : ℕ} (r : Ready n ([],z)) :
    n + Standard.F 6 z < TREE 3 := by
  obtain ⟨h, xs, prior, legal, paid, safe⟩ := r
  obtain ⟨ys, joined, big, _⟩ := extend h legal paid safe
  have le : z ≤ resource ([],z) := (Larger.resource_valid h).2.1
  have grow : Standard.F 6 z ≤ F 6 (resource ([],z)) := by
    have eq : Standard.F 6 = F 6 := by simpa using Standard.finite_level_eq 6
    rw [eq]
    simpa using finite_level_input 6 le
  apply lt_of_lt_of_le _ ((TREE_spec 3).2 _ ⟨xs ++ ys, joined, rfl⟩)
  rw [List.length_append]
  exact Nat.add_lt_add_of_le_of_lt prior (grow.trans_lt big)

private theorem carry {s t : State} {n : ℕ} (trace : Standard.Run s t)
    (r : Ready n s) : Ready n t := by
  induction trace with
  | refl => exact r
  | tail _ next prev => exact advance next prev

/-- Count both the entire opening and the clock at the final state. -/
theorem strong {x : ℕ} (pos : 0 < x) {xs : List (Tree 3)} (legal : Legal xs)
    (paid : 410 + 133*x + 1000*(1000 + 2*x + 10) ≤ 1 + xs.length)
    (avoid : ∀ (hi : Set.Iio (S 0)) (lo : Set.Iio (S 3)) {p u},
      Clock p → u ∈ xs → ¬ Embeds u (carrier hi lo p).physical) :
    xs.length + Standard.F 6 (Standard.F (S 3 + S 0) x) < TREE 3 := by
  cases x with
  | zero => exact False.elim ((Nat.lt_irrefl 0) pos)
  | succ n =>
    have start : Ready xs.length (initial n) := by
      refine ⟨Seen.beginRun n, xs, le_rfl, legal, (Larger.initial_payment n).trans paid, ?_⟩
      rintro v h _ u _ hu ⟨p, clk, rfl⟩
      exact avoid _ _ clk hu
    apply terminal
    apply carry _ start
    rw [Standard.F_endpoint]
    exact Standard.compile _ ((Standard.endpoint_entry (n+1)).lt.trans endpoint_lt_four).le _ []

theorem bound {x : ℕ} (pos : 0 < x) {xs : List (Tree 3)} (legal : Legal xs)
    (paid : 410 + 133*x + 1000*(1000 + 2*x + 10) ≤ 1 + xs.length)
    (avoid : ∀ (hi : Set.Iio (S 0)) (lo : Set.Iio (S 3)) {p u},
      Clock p → u ∈ xs → ¬ Embeds u (carrier hi lo p).physical) :
    xs.length + Standard.F (S 3 + S 0) x < TREE 3 :=
  (Nat.add_lt_add_left (Standard.F_grows 6 (pos.trans (Standard.F_grows _ pos))) xs.length).trans
    (strong pos legal paid avoid)

#print axioms strong
#print axioms bound

end TreeBounds.Surplus
