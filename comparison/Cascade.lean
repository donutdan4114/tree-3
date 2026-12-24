import TreeBounds.VariableRun

/-!
Carry unused time through every step of the stack computation.

Each numerical increment funds one more application of the level-six
function to the spare clock budget. At an intermediate state with
number v we reserve 1000 * (fuel x v - 20) vertices beyond the ordinary
allowance. We play the last clock at this larger parameter as well.
-/
noncomputable section
namespace TreeBounds.Cascade
open OrdinalTrees Larger
open Grade (resource)

open Function

private theorem expand (a : ℕ) :
    F 6 a = (F 5)^[a] a := by
  have eq : (6:O) = Order.succ (5:O) := by rw [Order.succ_eq_add_one]; norm_num
  rw [eq]
  exact fast_succ _ _ _

private theorem many (k : ℕ) {x : ℕ} (pos : 0 < x) :
    2^k*x ≤ (F 5)^[k] x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply',pow_succ,Nat.mul_right_comm]
    apply (Nat.mul_le_mul_right 2 ih).trans
    let u := (F 5)^[k] x
    have up : 0 < u := (Nat.mul_pos (Nat.pow_pos (by decide : 0<2)) pos).trans_le ih
    have one : F 1 u = u*2 := by
      rw [show (1:O) = Order.succ 0 by simp, F, fast_succ, fast_zero]
      simp [Nat.succ_iterate,mul_two]
    change u*2 ≤ F 5 u
    rw [← one]
    simpa using finite_level_index up (by decide : 1 ≤ 5)

private theorem replenish {p b : ℕ} (hp : 1000 ≤ p) :
    F 5 p + 1000*F 6 b ≤ F 6 (p+(b-20)) := by
  let q := p+(b-20)
  let m := b+1
  let v := (F 5)^[m] q
  have qpos : 0<q := by unfold q; omega
  have grow : ∀ y, 0 < y → y < F 5 y := fast_grows paperSystem _
  have counts := iterate_mono_count grow qpos
  have mono : Monotone (F 5) := by simpa using finite_level_input 5
  have bit : F 5 p ≤ v := (mono (show p≤q by unfold q; omega)).trans
    (counts.monotone (show 1 ≤ m by unfold m; omega))
  have atleast : F 6 b ≤ v := by
    rw [expand]
    exact ((mono.iterate _) (show b≤q by unfold q; omega)).trans
      (counts.monotone (show b ≤ m from Nat.le_succ _))
  have pos : 0<v := (show 0<p by omega).trans ((grow _ (by omega : 0<p)).trans_le bit)
  rw [expand (p+(b-20))]
  apply le_trans _ (counts.monotone (show 10+m ≤ q by unfold m q; omega))
  rw [iterate_add_apply]
  change _ ≤ (F 5)^[10] v
  apply le_trans _ (many 10 pos)
  norm_num
  omega

private def fuel (x v : ℕ) := (F 6)^[v-x] 20
private theorem tick {x : ℕ} {s t : State} (step : Standard.Move s t) :
    fuel x t.2 ≤ F 6 (fuel x s.2) := by
  have le : t.2 ≤ s.2+1 := by cases step <;> simp
  unfold fuel
  rw [←iterate_succ_apply' (F 6) (s.2-x) 20]
  exact (iterate_mono_count (show ∀ y, 0<y → y<F 6 y from fast_grows _ _) (by decide : 0<20)).monotone (by omega)

private def Free (xs : List (Tree 3)) (s : State) : Prop :=
  ∀ {v : State} (h : Seen v), stackRank v.1 ≤ stackRank s.1 →
    ∀ {u y}, u ∈ xs → encodes h y → ¬ Embeds u y

private def Ready (x n : ℕ) (s : State) : Prop :=
  ∃ (h : Seen s) (xs : List (Tree 3)),
    n ≤ xs.length ∧ Legal xs ∧ needed h + 1000 * (fuel x s.2 - 20) ≤ 1 + xs.length ∧ Free xs s

private theorem ordered {s t : State} {a : Seen s} {b : Seen t}
    {u v : Tree 3} (hu : encodes a u) (hv : encodes b v) (e : Embeds u v) :
    stackRank s.1 ≤ stackRank t.1 := by
  rcases hu with ⟨p, _, rfl⟩
  rcases hv with ⟨q, k, rfl⟩
  have key := (physical_carrier k e).left
  unfold Larger.high low at key
  simpa only [Ordinal.div_add_mod] using key

/-- The next legal segment has fixed registers and a variable clock. -/
private theorem extend {x : ℕ} {s : State} (h : Seen s) {xs : List (Tree 3)}
    (hx : Legal xs) (pay : needed h + 1000 * (fuel x s.2 - 20) ≤ 1 + xs.length) (ok : Free xs s) :
    ∃ ys : List (Tree 3), Legal (xs ++ ys) ∧
      F 6 (resource s + (fuel x s.2 - 20)) < ys.length ∧ ∀ u ∈ ys, encodes h u := by
  have foot : 1000 ≤ resource s + (fuel x s.2 - 20) :=
    (Larger.resource_valid h).1.trans (Nat.le_add_right _ _)
  have fit : DigitClock.FixedRegisters.coreCost (Larger.high h) (low s) +
      1000*(resource s + (fuel x s.2 - 20) + 10) ≤ 1 + xs.length := by
    unfold needed at pay
    omega
  obtain ⟨ys, fits, bad, codes, big⟩ :=
    DigitClock.FixedRegisters.block (Larger.high h) (low s) foot fit
  refine ⟨ys, ⟨?_, ?_⟩, big, codes⟩
  · exact (fits_append 1 xs ys).2 ⟨hx.1, fits⟩
  · apply List.pairwise_append.2
    exact ⟨hx.2, bad, fun _ hu v hv => ok h le_rfl hu (codes v hv)⟩

private theorem advance {x n : ℕ} {s t : State} (step : Standard.Move s t)
    (r : Ready x n s) : Ready x n t := by
  obtain ⟨seen, xs, prior, legal, paid, safe⟩ := r
  obtain ⟨ys, joined, big, codes⟩ := extend (x:=x) seen legal paid safe
  refine ⟨seen.tail step, xs ++ ys, ?_, joined, ?_, ?_⟩
  · exact prior.trans (by simp)
  · have hp : 1000 ≤ resource s := (Larger.resource_valid seen).1
    have cost : needed (seen.tail step) ≤ NormalizationBudget.allowance (resource s) :=
      Larger.lower_instruction_budget seen step
    have cheap := cost.trans_lt (NormalizationBudget.allowance_lt_five hp)
    have next := tick (x:=x) step
    have ample := (replenish (b:=fuel x s.2) hp).trans big.le
    rw [List.length_append]
    omega
  · intro v h smaller u y member hy e
    have lt := smaller.trans_lt step.decreases
    rcases List.mem_append.1 member with left | right
    · exact safe h lt.le left hy e
    · exact (not_le_of_gt lt) (ordered (codes u right) hy e)

private theorem terminal {x n z : ℕ} (r : Ready x n ([],z)) :
    n + (Standard.F 6)^[z-x+1] 20 < TREE 3 := by
  obtain ⟨h, xs, prior, legal, paid, safe⟩ := r
  obtain ⟨ys, joined, big, _⟩ := extend (x:=x) h legal paid safe
  have hp : 1000 ≤ resource ([],z) := (Larger.resource_valid h).1
  have grow : (Standard.F 6)^[z-x+1] 20 ≤ F 6 (resource ([],z) + (fuel x z - 20)) := by
    have eq : Standard.F 6 = F 6 := by simpa using Standard.finite_level_eq 6
    rw [eq,iterate_succ_apply']
    have mono : Monotone (F 6) := by simpa using finite_level_input 6
    apply mono
    change fuel x z ≤ resource ([],z) + (fuel x z - 20)
    omega
  apply lt_of_lt_of_le _ ((TREE_spec 3).2 _ ⟨xs ++ ys, joined, rfl⟩)
  rw [List.length_append]
  exact Nat.add_lt_add_of_le_of_lt prior (grow.trans_lt big)

private theorem carry {s t : State} {x n : ℕ} (trace : Standard.Run s t)
    (r : Ready x n s) : Ready x n t := by
  induction trace with
  | refl => exact r
  | tail _ next prev => exact advance next prev

/-- Keep the opening and iterate the clock for the increase in the output. -/
theorem strong {x : ℕ} (pos : 0 < x) {xs : List (Tree 3)} (legal : Legal xs)
    (paid : 410 + 133*x + 1000*(1000 + 2*x + 10) ≤ 1 + xs.length)
    (avoid : ∀ (hi : Set.Iio (S 0)) (lo : Set.Iio (S 3)) {p u},
      Clock p → u ∈ xs → ¬ Embeds u (carrier hi lo p).physical) :
    xs.length + (Standard.F 6)^[Standard.F (S 3 + S 0) x - x + 1] 20 < TREE 3 := by
  cases x with
  | zero => exact False.elim ((Nat.lt_irrefl 0) pos)
  | succ n =>
    have start : Ready (n+1) xs.length (initial n) := by
      refine ⟨Seen.beginRun n, xs, le_rfl, legal, ?_, ?_⟩
      · simpa [initial, fuel] using ((Larger.initial_payment n).trans paid)
      rintro v h _ u _ hu ⟨p, clk, rfl⟩
      exact avoid _ _ clk hu
    apply terminal
    apply carry _ start
    rw [Standard.F_endpoint]
    exact Standard.compile _ ((Standard.endpoint_entry (n+1)).lt.trans endpoint_lt_four).le _ []

theorem output {x : ℕ} (six : 6 ≤ x) :
    4*x ≤ Standard.F (S 3 + S 0) x := by
  have small : (x:O) ≤ S 3 + S 0 :=
    ((Ordinal.nat_lt_omega0 x).trans (omega_lt_S 3)).le.trans (Ordinal.le_add_right _ _)
  have pos : 0 < x := by omega
  have numeric := Standard.finite_level_bound pos small endpoint_lt_four.le
  rw [Standard.finite_level_eq x] at numeric
  have lifted : F 6 x ≤ F (x:O) x := by simpa using finite_level_index pos six
  apply le_trans _ (lifted.trans numeric)
  rw [expand]
  have grow : ∀ y, 0 < y → y < F 5 y := fast_grows paperSystem _
  exact (many 2 pos).trans ((iterate_mono_count grow pos).monotone (by omega : 2≤x))

private theorem saved (n : ℕ) : 20 + 20*n ≤ (F 6)^[n] 20 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply']
    let y := (F 6)^[n] 20
    have pos : 0 < y := by unfold y; omega
    have twice : 2*y ≤ F 6 y := by
      rw [expand]
      have grow : ∀ a, 0 < a → a < F 5 a := fast_grows paperSystem _
      exact (many 1 pos).trans ((iterate_mono_count grow pos).monotone pos)
    change 20 + 20*(n+1) ≤ F 6 y
    change 20+20*n ≤ y at ih
    omega

theorem shift {x z : ℕ} (lo : 4*x ≤ z) :
    (Standard.F 6)^[z/2+1] z ≤ (Standard.F 6)^[z-x+1] 20 := by
  have eq : Standard.F 6 = F 6 := by simpa using Standard.finite_level_eq 6
  rw [eq]
  have mono : Monotone (F 6) := by simpa using finite_level_input 6
  have counts := iterate_mono_count (show ∀ y, 0<y → y<F 6 y from fast_grows _ _) (by decide : 0<20)
  apply le_trans _ (counts.monotone (show z/2+1+z/4 ≤ z-x+1 by omega))
  rw [iterate_add_apply (F 6) (z/2+1) (z/4)]
  exact (mono.iterate _) (le_trans (by omega : z ≤ 20 + 20*(z/4)) (saved _))

/-- Start at the complete output and iterate level six half that many times, plus one. -/
theorem half {x : ℕ} (six : 6 ≤ x) {xs : List (Tree 3)} (legal : Legal xs)
    (paid : 410 + 133*x + 1000*(1000 + 2*x + 10) ≤ 1 + xs.length)
    (avoid : ∀ (hi : Set.Iio (S 0)) (lo : Set.Iio (S 3)) {p u},
      Clock p → u ∈ xs → ¬ Embeds u (carrier hi lo p).physical) :
    xs.length + (Standard.F 6)^[Standard.F (S 3 + S 0) x / 2 + 1]
      (Standard.F (S 3 + S 0) x) < TREE 3 :=
  (Nat.add_le_add_left (shift (output six)) xs.length).trans_lt
    (strong (by omega : 0 < x) legal paid avoid)

theorem outruns {x : ℕ} (six : 6 ≤ x) :
    Standard.F 6 (Standard.F (S 3 + S 0) x) <
      (Standard.F 6)^[Standard.F (S 3 + S 0) x / 2 + 1] (Standard.F (S 3 + S 0) x) := by
  let z := Standard.F (S 3 + S 0) x
  have big : 4*x ≤ z := output six
  have grow : ∀ y, 0 < y → y < Standard.F 6 y := fun _ p => Standard.F_grows _ p
  exact (iterate_mono_count grow (show 0 < z by omega)) (by omega : 1 < z / 2 + 1)

#print axioms outruns
#print axioms half

#print axioms strong
end TreeBounds.Cascade
end
