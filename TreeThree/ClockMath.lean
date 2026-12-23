import TreeThree.Bracket

/-! Monotone numerical recurrences for the two phases preceding the
comb game. Their inverses use the same search as Bracket.bisect. -/
namespace TreeThree.ClockMath
open Cascade (close)
open Layers (top run)

theorem closeMono : Monotone close := by
  intro a b e
  exact (Layers.run_mono 0 (top a+1) e).trans
    (Layers.run_more 0 b (by unfold top; omega))

theorem closeLarge (s : Nat) : 2*s ≤ close s := by
  rw [MarkerGrowth.closeDouble]
  exact Nat.mul_le_mul_left 2 (Layers.run_more 1 s (Nat.zero_le (top s)))

/-- At least one turn remains after paying the overhead d+1. -/
def nest (d : Nat) (g : Nat → Nat) (t : Nat) : Nat :=
  if d+1 < t then d+1 + g (nest d g (t-(d+1))) else t
termination_by t
decreasing_by omega

variable {d : Nat} {g : Nat → Nat}

theorem nestLarge (grow : ∀ t, 2*t ≤ g t) (t : Nat) :
    t ≤ nest d g t ∧ (d+1<t → t < nest d g t) := by
  rw [nest]
  split
  · have a := (nestLarge grow (t-(d+1))).1
    have b := grow (nest d g (t-(d+1)))
    omega
  omega
termination_by t
decreasing_by omega

theorem nestMono (mon : Monotone g) (grow : ∀ t, 2*t ≤ g t) : Monotone (nest d g) := by
  intro x y le
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    by_cases sm : d+1 < x
    · have cmp := ih (y-(d+1)) (by omega) (show x-(d+1) ≤ y-(d+1) by omega)
      rw [nest.eq_1 d g x,if_pos sm,nest.eq_1 d g y,if_pos (by omega)]
      exact Nat.add_le_add_left (mon cmp) _
    rw [nest.eq_1 d g x,if_neg sm]
    exact le.trans (nestLarge grow y).1

theorem budget {p : Nat → Nat} (mon : Monotone g) (hi : ∀ t, t ≤ p t)
    (step : ∀ s, 1 ≤ s → d+1 + g (p s) ≤ p (s+(d+1))) (t : Nat) :
    nest d g t ≤ p t := by
  rw [nest]
  split
  · have h := budget mon hi step (t-(d+1))
    have next := step (t-(d+1)) (by omega)
    rw [Nat.sub_add_cancel (by omega : d+1 ≤ t)] at next
    exact (Nat.add_le_add_left (mon h) _).trans next
  exact hi t
termination_by t
decreasing_by omega

def binary := nest 3 close
def ternary := nest 2 (fun x => close (binary x))

theorem binaryMono : Monotone binary := nestMono closeMono closeLarge
theorem binaryLarge (t : Nat) : t ≤ binary t ∧ (4<t → t < binary t) :=
  nestLarge closeLarge t

theorem pairLarge (t : Nat) : 2*t ≤ close (binary t) :=
  (Nat.mul_le_mul_left 2 (binaryLarge t).1).trans (closeLarge _)

theorem ternaryMono : Monotone ternary := nestMono (closeMono.comp binaryMono) pairLarge
theorem ternaryLarge (t : Nat) : t ≤ ternary t ∧ (3<t → t < ternary t) :=
  nestLarge (g:=fun x => close (binary x)) pairLarge t

def bisect (f : Nat → Nat) (b l r : Nat) : Nat :=
  if l+1 < r then
    let m := (l+r)/2
    if f m ≤ b then bisect f b m r else bisect f b l m
  else l
termination_by r-l
decreasing_by all_goals omega

theorem adjacent {b l r : Nat} (mon : Monotone g) (left : g l ≤ b) (right : b < g r) :
    g (bisect g b l r) ≤ b ∧ b < g (bisect g b l r + 1) := by
  have lt : l < r := by
    by_contra bad
    have := mon (by omega : r ≤ l)
    omega
  rw [bisect]
  split
  · dsimp only
    split
    · exact adjacent mon (by assumption) right
    · exact adjacent mon left (by omega)
  · rw [show l+1=r by omega]
    exact ⟨left,right⟩
termination_by r-l
decreasing_by all_goals omega

def back (f : Nat → Nat) (b : Nat) := bisect f b 0 (b+1)

theorem inverse (mon : Monotone g) (small : g 0 = 0) (big : ∀ t, t ≤ g t) (b x : Nat) :
    g x ≤ b ↔ x ≤ back g b := by
  have left : g 0 ≤ b := by rw [small]; omega
  have span : g (back g b) ≤ b ∧ b < g (back g b + 1) := adjacent mon left (big (b+1))
  constructor
  · intro h
    by_contra bad
    have := mon (by omega : back g b + 1 ≤ x)
    omega
  exact fun h => (mon h).trans span.1

theorem binaryInv : ∀ b x, binary x ≤ b ↔ x ≤ back binary b := inverse binaryMono (by unfold binary; rw [nest]; rfl)
  (fun t => (binaryLarge t).1)
theorem ternaryInv : ∀ b x, ternary x ≤ b ↔ x ≤ back ternary b := inverse ternaryMono (by unfold ternary; rw [nest]; rfl)
  (fun t => (ternaryLarge t).1)

#print axioms binaryMono
#print axioms ternaryMono
#print axioms inverse
end TreeThree.ClockMath
