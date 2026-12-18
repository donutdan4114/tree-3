import TreeThree.SpineStart
import TreeThree.SpineCompare

/-!
A counter at the outside of the tree pays one vertex plus its value.
The first block raises the available budget, then each further block
pays for the next diagonal iterate. Only the final length needs trimming.
-/
namespace TreeThree.Spine
open GoucherRuns
open MarkerGrowth (iterate)

variable (P : Nat → Nat → Nat → Prop) (Q : Nat → Nat → Nat → Nat → Prop)

/-- A weak-tree block can be lifted through any number of zero counters. -/
private theorem warm
    (base : ∀ x t, x + 4 ≤ t → P 0 t (2 * weak x))
    (single : ∀ d t n, P d t n → Q d 0 (t+1) n)
    (forget : ∀ d m t n, Q d m t n → P (d+1) t n)
    (trim : ∀ d t n p, P d t n → p ≤ n → P d t p)
    (d x t : Nat) (ht : x+d+4 ≤ t) : P d t (2*x) := by
  induction d generalizing t with
  | zero =>
    exact trim 0 t _ _ (base x t (by omega)) (Nat.mul_le_mul_left _ (weakGrow x).le)
  | succ d ih =>
    have q := single d (t-1) _ (ih (t-1) (by omega))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at q
    exact forget d 0 t _ q

/-- Run the counters m down to zero. Keep the combined lengths until
the end, since the abstract trimming rule acts only on P. -/
private theorem descend
    (single : ∀ d t n, P d t n → Q d 0 (t+1) n)
    (push : ∀ d m t n p, P d t n → Q d m (t+m+2+n) p → Q d (m+1) (t+m+2) (n+p))
    (d : Nat) (step : ∀ x t, 2*x+2*d+4 ≤ t → P d t (2*D d x))
    (m x t : Nat) (ht : 2*x+2*d+4+m+1 ≤ t) :
    ∃ n, Q d m t n ∧ 2*iterate (D d) (m+1) x ≤ n := by
  induction m generalizing x t with
  | zero =>
    have q := single d (t-1) _ (step x (t-1) (by omega))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at q
    exact ⟨_,q,Nat.le_refl _⟩
  | succ m ih =>
    let u := t-m-2
    have start : u+m+2=t := by unfold u; omega
    have first := step x u (by omega)
    obtain ⟨p,tail,len⟩ := ih (D d x) (u+m+2+2*D d x)
      (by omega)
    have q := push d m u _ p first tail
    rw [start] at q
    exact ⟨_,q,len.trans (Nat.le_add_left _ _)⟩

theorem schedule
    (base : ∀ x t, x + 4 ≤ t → P 0 t (2 * weak x))
    (single : ∀ d t n, P d t n → Q d 0 (t+1) n)
    (push : ∀ d m t n p, P d t n → Q d m (t+m+2+n) p → Q d (m+1) (t+m+2) (n+p))
    (forget : ∀ d m t n, Q d m t n → P (d+1) t n)
    (trim : ∀ d t n p, P d t n → p ≤ n → P d t p)
    (d x t : Nat) (ht : 2*x+2*d+4 ≤ t) : P d t (2*D d x) := by
  induction d generalizing x t with
  | zero => exact base x t (by omega)
  | succ d ih =>
    rw [D]
    rcases x with _|m
    · exact warm P Q base single forget trim (d+1) 0 t (by omega)
    let u := t-m-2
    have start : u+m+2=t := by unfold u; omega
    have first := warm P Q base single forget trim d (m+1) u (by omega)
    obtain ⟨p,tail,len⟩ := descend P Q single push d ih m (m+1)
      (u+m+2+2*(m+1)) (by omega)
    have q := push d m u _ p first tail
    rw [start] at q
    exact trim _ _ _ _ (forget d _ t _ q) (by omega)

#print axioms schedule
end TreeThree.Spine
