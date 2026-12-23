import TreeThree.SegmentGrowth

/-!
Two levels of iteration. Each row consumes one vertex for the root and
one per unit of its counter. At a boundary the same starting budget
must accommodate both a preliminary block and the next diagonal input.
-/
namespace TreeThree.Segment
open GoucherRuns
open MarkerGrowth (iterate)

variable (P : Nat → Nat → Nat → Nat → Prop) (Q : Nat → Nat → Nat → Nat → Nat → Prop)

/-- Lift a weak-tree block through r boundaries, then k zero counters. -/
private theorem warm
    (base : ∀ x t, x+4 ≤ t → P 0 0 t (2*weak x))
    (single : ∀ r k t n, P r k t n → Q r k 0 (t+1) n)
    (forget : ∀ r k m t n, Q r k m t n → P r (k+1) t n)
    (trim : ∀ r k t n p, P r k t n → p ≤ n → P r k t p)
    (tag : ∀ r k t n, P r k t n → P (r+1) 0 (t+3) n)
    (r k x t : Nat) (fit : x+k+3*r+4 ≤ t) : P r k t (2*x) := by
  induction k generalizing t with
  | zero =>
    induction r generalizing t with
    | zero =>
      exact trim 0 0 t _ _ (base x t (by omega)) (Nat.mul_le_mul_left _ (weakGrow x).le)
    | succ r ih =>
      have p := tag r 0 (t-3) _ (ih (t-3) (by omega))
      rwa [Nat.sub_add_cancel (by omega : 3 ≤ t)] at p
  | succ k ih =>
    have q := single r k (t-1) _ (ih (t-1) (by omega))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at q
    exact forget r k 0 t _ q

/-- Run the counters m down to zero with the input updated after each block. -/
private theorem counters
    (single : ∀ r k t n, P r k t n → Q r k 0 (t+1) n)
    (push : ∀ r k m t n p, P r k t n → Q r k m (t+m+2+n) p →
      Q r k (m+1) (t+m+2) (n+p))
    (r k : Nat) (step : ∀ x t, 2*x+k+4*r+4 ≤ t → P r k t (2*G r k x))
    (m x t : Nat) (fit : 2*x+k+4*r+4+m+1 ≤ t) :
    ∃ n, Q r k m t n ∧ 2*iterate (G r k) (m+1) x ≤ n := by
  induction m generalizing x t with
  | zero =>
    have q := single r k (t-1) _ (step x (t-1) (by omega))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at q
    exact ⟨_,q,Nat.le_refl _⟩
  | succ m ih =>
    let u := t-m-2
    have start : u+m+2 = t := by unfold u; omega
    have first := step x u (by omega)
    obtain ⟨p,tail,len⟩ := ih (G r k x) (u+m+2+2*G r k x) (by omega)
    have q := push r k m u _ p first tail
    rw [start] at q
    exact ⟨_,q,len.trans (Nat.le_add_left _ _)⟩

/-- At a fixed segment, first play counter x with a preliminary block.
The remaining x counters can then afford all x iterations. -/
private theorem rows
    (single : ∀ r k t n, P r k t n → Q r k 0 (t+1) n)
    (push : ∀ r k m t n p, P r k t n → Q r k m (t+m+2+n) p →
      Q r k (m+1) (t+m+2) (n+p))
    (forget : ∀ r k m t n, Q r k m t n → P r (k+1) t n)
    (trim : ∀ r k t n p, P r k t n → p ≤ n → P r k t p)
    (start : ∀ r k x t, x+k+3*r+4 ≤ t → P r k t (2*x))
    (r : Nat) (initial : ∀ x t, 2*x+4*r+4 ≤ t → P r 0 t (2*G r 0 x))
    (k x t : Nat) (fit : 2*x+k+4*r+4 ≤ t) : P r k t (2*G r k x) := by
  induction k generalizing x t with
  | zero => exact initial x t (by omega)
  | succ k ih =>
    change P r (k+1) t (2*iterate (G r k) x x)
    cases x with
    | zero => exact start r (k+1) 0 t (by omega)
    | succ m =>
      let u := t-m-2
      have eq : u+m+2 = t := by unfold u; omega
      have first := start r k (m+1) u (by omega)
      obtain ⟨p,tail,len⟩ := counters P Q single push r k ih m (m+1)
        (u+m+2+2*(m+1)) (by omega)
      have q := push r k m u _ p first tail
      rw [eq] at q
      exact trim _ _ _ _ _ (forget r k _ t _ q) (by omega)

theorem schedule
    (base : ∀ x t, x+4 ≤ t → P 0 0 t (2*weak x))
    (single : ∀ r k t n, P r k t n → Q r k 0 (t+1) n)
    (push : ∀ r k m t n p, P r k t n → Q r k m (t+m+2+n) p →
      Q r k (m+1) (t+m+2) (n+p))
    (forget : ∀ r k m t n, Q r k m t n → P r (k+1) t n)
    (trim : ∀ r k t n p, P r k t n → p ≤ n → P r k t p)
    (tag : ∀ r k t n, P r k t n → P (r+1) 0 (t+3) n)
    (doubleTag : ∀ r k t n p, P r (k+1) t n → P r k (t+n) p → P (r+1) 0 (t+3) (n+p))
    (r k x t : Nat) (fit : 2*x+k+4*r+4 ≤ t) : P r k t (2*G r k x) := by
  have start := warm P Q base single forget trim tag
  induction r generalizing k x t with
  | zero =>
    exact rows P Q single push forget trim start 0
      (fun y s hs => base y s (by omega)) k x t fit
  | succ r ih =>
    refine rows P Q single push forget trim start (r+1) ?_ k x t fit
    intro y s hs
    have first := start r (y+1) y (s-3) (by omega)
    have tail := ih y y (s-3+2*y) (by omega)
    have joined := doubleTag r y (s-3) _ _ first tail
    rw [Nat.sub_add_cancel (by omega : 3 ≤ s)] at joined
    exact trim _ _ _ _ _ joined (Nat.le_add_left _ _)

#print axioms schedule
end TreeThree.Segment
