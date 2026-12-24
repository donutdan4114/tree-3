import Fresh
import TreeThree.PrefixWidth

/-! The three-fork prefix increases the rounded lower bound even if
the previous maximum came from the ordinal simulation. -/
noncomputable section
namespace TreeBounds.Prefix
open Function TreeThree
open TreeThree.Bracket (score last)
open PhaseBudget (width clock start finish family)
open PrefixWidth (bank)
open GlobalExchange (peak)

def limit := Ladder.funded (9+60*bank)
def cap := Compare.best Cube.gain limit
def base := max PrefixWidth.extend (max (Fresh.base+4*bank) (5+60*bank+cap))
def low := score (last (finish base)+1)

theorem funds : Fresh.limit ≤ limit := by
  have aux {b w : ℕ} (h : 64*w ≤ b) :
      Ladder.funded (9+60*w) ≤ Ladder.funded (9+60*b) := by
    unfold Ladder.funded
    omega
  exact aux PrefixWidth.rich

theorem pos : 0 < Fresh.limit := Fresh.pos.trans_le Fresh.funds

theorem oldCap : Fresh.cap ≤ cap := by
  obtain ⟨x,h,fit,e⟩ := Compare.attained Cube.gain pos
  exact e.trans_le (Compare.covered Cube.gain h (fit.trans funds))

theorem possible {x : ℕ} (hx : 0 < x) (fit : x ≤ limit) :
    Cube.gain x < peak start family := by
  have a {b w : ℕ} (le : 64*b ≤ w) (p : 0 < Ladder.funded (9+60*b))
      (h : x ≤ Ladder.funded (9+60*b)) :
      410+133*x+1000*(1000+2*x+10) ≤ 10+w := by
    unfold Ladder.funded at *
    omega
  have cost : 410+133*x+1000*(1000+2*x+10) ≤ start :=
    a PrefixWidth.reserve (pos.trans_le funds) fit
  obtain ⟨xs,ok,bad,big,enc⟩ := Cube.engine.simulation hx cost
  exact big.trans_le (LocalCarrier.map ok bad enc)

/-- The local branch grows by at least one unit per jump. The reserve
pays for the additive terms in all previous simulation branches. -/
theorem early : base < clock := by
  obtain ⟨x,h,fit,e⟩ := Compare.attained Cube.gain (pos.trans_le funds)
  have good : cap < peak start family := e.trans_lt (possible h fit)
  have local₁ : PhaseBudget.boost + 4*ExtraWidth.bank ≤ ExtraWidth.extend :=
    PrefixWidth.raise (PhaseBudget.prior.trans PhaseBudget.old) _
  have local₂ : ExtraWidth.extend + 4*GuardWidth.bank ≤ GuardWidth.extend :=
    PrefixWidth.raise PrefixWidth.previous _
  have cross {b t r w u v c d f g y z l k : ℕ}
      (i : w ≤ r) (j : 64*r ≤ t) (s : 64*t ≤ b) (a : 64*b ≤ u)
      (o : f < g) (p : g < c) (q : c ≤ d) (m : d < v)
      (a₁ : y+4*r ≤ z) (a₂ : z+4*t ≤ l) (a₃ : l+4*b ≤ k) (a₄ : k < 5+(u+v)) :
      max (max l (max (max z (max (max y (5+w+f)+4*r) (5+60*r+g))+4*t)
        (5+60*t+c)) + 4*b) (5+60*b+d) < 5+(u+v) := by omega
  exact max_lt PrefixWidth.capacity
    (cross ExtraWidth.oldWidth GuardWidth.rich PrefixWidth.rich PrefixWidth.reserve
      Refined.oldCap Fresh.oldCap oldCap good local₁ local₂ PrefixWidth.localGap PrefixWidth.capacity)

theorem improves : Fresh.base+4*bank ≤ base :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem previous : 30 ≤ Fresh.base :=
  Fresh.previous.trans ((Nat.le_add_right _ _).trans Fresh.improves)

theorem lower : finish base < low ∧ low ≤ FriedmanOrderBridge.TREE 3 := by
  have h : finish base < FriedmanOrderBridge.TREE 3 := by
    rw [PhaseBudget.formula]
    exact PhaseBudget.rise early
  have lo := previous.trans ((Nat.le_add_right _ _).trans improves)
  have a : 7 ≤ finish base := by
    have m := PhaseBudget.shift lo
    unfold Repeated.climb at m
    omega
  rw [Bracket.formula] at h ⊢
  exact ⟨lt_of_not_ge (fun bad => (Nat.not_succ_le_self _)
    ((Bracket.inverse a _).mp bad)), Bracket.mono
      (Nat.lt_of_not_ge (fun bad => (not_le_of_gt h) ((Bracket.inverse a _).mpr bad)))⟩

private theorem equalIter (f : ℕ → ℕ) (i x : ℕ) :
    f^[i] x = MarkerGrowth.iterate f i x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => exact ih _

theorem lowerGap : score^[bank] Fresh.low < low := by
  have big : 3 ≤ bank := by have := PrefixWidth.rich; have := PrefixWidth.old; omega
  rw [equalIter]
  exact ((ScoreRun.rounded previous big).trans
    (PhaseBudget.rise.monotone improves)).trans_lt lower.1

theorem interval : Fresh.low < low ∧ low ≤ FriedmanOrderBridge.TREE 3 ∧
    FriedmanOrderBridge.TREE 3 ≤ Fresh.high :=
  ⟨Refined.inflation.trans_lt lowerGap,lower.2,Fresh.bounds.1⟩

theorem separation :
    GuardTriple.gain^[7] GuardWidth.bank < bank ∧
    score^[bank] Fresh.low < low ∧ low ≤ FriedmanOrderBridge.TREE 3 ∧
    FriedmanOrderBridge.TREE 3 ≤ Fresh.high :=
  ⟨by rw [equalIter]; exact PrefixWidth.surplus,lowerGap,lower.2,Fresh.bounds.1⟩

#check interval
#check separation
#print axioms funds
#print axioms oldCap
#print axioms possible
#print axioms early
#print axioms lower
#print axioms lowerGap
#print axioms interval
#print axioms separation
end TreeBounds.Prefix
end
