import Fresh

/-! Repeat the score diagonal itself before comparing with the
structural hierarchy. No monotonicity of that hierarchy is assumed. -/
noncomputable section
namespace TreeBounds.Iteration
open Function TreeThree Ordinal StandardTransfer
open TrimSeed (cut limit)
open Fresh (high)
open Refined (lift)
open TreeThree.Bracket (score)

def self (f : ℕ → ℕ) (x : ℕ) := f^[x] x

private theorem inflate {f : ℕ → ℕ} (hf : ∀ i, i ≤ f i) (x n : ℕ) : x ≤ f^[n] x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    exact ih.trans (hf _)

private theorem replay {f g : ℕ → ℕ}
    (hf : ∀ i, i ≤ f i) (hg : ∀ i, i ≤ g i)
    (step : ∀ {x y}, 10 ≤ x → x ≤ y → f x ≤ g y)
    {x y i j : ℕ} (h : 10 ≤ x) (e : x ≤ y) (k : i ≤ j) : f^[i] x ≤ g^[j] y := by
  have first : f^[i] x ≤ g^[i] y := by
    induction i with
    | zero => exact e
    | succ n ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      exact step (h.trans (inflate hf x n)) (ih (by omega))
  rw [←Nat.sub_add_cancel k,iterate_add_apply]
  exact first.trans (inflate hg _ _)

private theorem selfLarge {f : ℕ → ℕ} (hf : ∀ i, i ≤ f i) (i : ℕ) : i ≤ self f i :=
  inflate hf i i

private theorem diagonal {f g : ℕ → ℕ}
    (hf : ∀ i, i ≤ f i) (hg : ∀ i, i ≤ g i)
    (step : ∀ {x y}, 10 ≤ x → x ≤ y → f x ≤ g y)
    {x y : ℕ} (h : 10 ≤ x) (e : x ≤ y) : self f x ≤ self g y :=
  replay hf hg step h e e

def twice := self lift
def thrice := self twice

theorem cover {x y : ℕ} (h : 10 ≤ x) (e : x ≤ y) : thrice x ≤ Standard.F cut y := by
  have ds (i : ℕ) : i ≤ Trim.diag i := by
    rcases Nat.eq_zero_or_pos i with rfl|p
    · exact Nat.zero_le _
    · exact (Trim.grow i p).le
  have one {u v : ℕ} (p : 10 ≤ u) (a : u ≤ v) : score u ≤ Trim.diag v :=
    (ScoreCost.diagonal p).trans (TrimSeed.diagMono a)
  have s := TreeThree.Bracket.grows
  have le : thrice x ≤ Standard.F TrimSeed.anchor y := by
    rw [TrimSeed.anchorEq]
    exact diagonal (selfLarge (selfLarge s)) (selfLarge (selfLarge ds))
      (diagonal (selfLarge s) (selfLarge ds) (diagonal s ds one)) h e
  exact le.trans (TrimSeed.reach (by omega) ((S_strict (by decide : 0<3)).trans_le
    TrimSeed.lower) (TrimSeed.smaller.le.trans endpoint_lt_four.le))

def count (x : ℕ) := Standard.F (Order.succ cut) x

theorem funds {x : ℕ} (hx : limit ≤ x) : high < Standard.F cut x := by
  have top := (Fresh.bounds.2.trans (min_le_right _ _)).trans (TrimSeed.universal hx)
  have h := TrimSeed.large.trans_le (TrimSeed.cheap.trans hx)
  have p := Standard.F_grows cut (by omega : 0 < x)
  omega

theorem uniform {x : ℕ} (hx : limit ≤ x) {b : O}
    (hb : Order.succ (Order.succ cut) ≤ b) (top : b ≤ index) :
    thrice^[count x] high < Standard.F b x := by
  have h := TrimSeed.large.trans_le (TrimSeed.cheap.trans hx)
  have g (i : ℕ) : i ≤ Standard.F cut i := by
    rcases Nat.eq_zero_or_pos i with rfl|p
    · exact Nat.zero_le _
    · exact (Standard.F_grows cut p).le
  have a := selfLarge (selfLarge (selfLarge TreeThree.Bracket.grows))
  have big := (by decide : 10 ≤ 1000).trans (DoubleTax.large.trans Fresh.bounds.1)
  exact (replay a g cover big (funds hx).le (le_refl (count x))).trans_lt
    ((Sharper.gain (a:=cut) (by omega : 2 ≤ x)).trans_le (TrimSeed.second hx hb top))

theorem paper {x : ℕ} (h : (Standard.F (S 3))^[3] 3 ≤ x) :
    thrice^[count x] high < Compare.F x :=
  uniform ((TrimSeed.original TrimSeed.edge.1).trans h)
    (TrimSeed.steps.trans Trim.smaller.le) le_rfl

theorem fixed {x : ℕ} (hx : limit ≤ x) : self thrice high < Compare.F x := by
  have h := TrimSeed.large.trans_le (TrimSeed.cheap.trans hx)
  have k : high ≤ count x := (funds hx).le.trans (successor_dominates _ _ (by omega : 0 < x))
  have a := selfLarge (selfLarge (selfLarge TreeThree.Bracket.grows))
  have m := uniform hx (TrimSeed.steps.trans Trim.smaller.le) (le_refl index)
  unfold self
  rw [←Nat.sub_add_cancel k,iterate_add_apply] at m
  exact (inflate a (thrice^[high] high) _).trans_lt m

#check paper
#check fixed
#print axioms cover
#print axioms uniform
#print axioms paper
#print axioms fixed
end TreeBounds.Iteration
end
