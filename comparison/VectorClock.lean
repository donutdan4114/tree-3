import GraftClock
import TreeThree.VectorWidth

/-! A variable number of coordinates raises the reserve. The two
candidates from GraftClock suffice after widening the funded range. -/
noncomputable section
namespace TreeBounds.VectorClock
open Function TreeThree
open TreeThree.Bracket (score last)
open PhaseBudget (width clock start finish family)
open VectorWidth (bank)
open GlobalExchange (peak)

def limit := Ladder.funded (9+60*bank)
def cap := Compare.best Cube.gain limit
def base := max VectorWidth.extend (5+60*bank+cap)
def low := score (last (finish base)+1)

theorem funds : GraftClock.limit ≤ limit := by
  have aux {b w : ℕ} (h : 64*w ≤ b) :
      Ladder.funded (9+60*w) ≤ Ladder.funded (9+60*b) := by
    unfold Ladder.funded
    omega
  exact aux VectorWidth.rich

theorem pos : 0 < GraftClock.limit := GraftClock.pos.trans_le GraftClock.funds

theorem oldCap : GraftClock.cap ≤ cap := by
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
    a VectorWidth.reserve (pos.trans_le funds) fit
  obtain ⟨xs,ok,bad,big,enc⟩ := Cube.engine.simulation hx cost
  exact big.trans_le (LocalCarrier.map ok bad enc)

theorem improves : GraftClock.base+4*bank ≤ base := by
  have step {b w c d l m : ℕ} (r : 64*w ≤ b) (s : c ≤ d) (g : l+4*b ≤ m) :
      max l (5+60*w+c)+4*b ≤ max m (5+60*b+d) := by omega
  exact step VectorWidth.rich oldCap VectorWidth.localGap

theorem early : base < clock := by
  obtain ⟨x,h,fit,e⟩ := Compare.attained Cube.gain (pos.trans_le funds)
  have good : cap < peak start family := e.trans_lt (possible h fit)
  have aux {b w c v : ℕ} (r : 64*b ≤ w) (h : c < v) : 5+60*b+c < 5+(w+v) := by omega
  exact max_lt VectorWidth.capacity (aux VectorWidth.reserve good)

theorem previous : 30 ≤ GraftClock.base :=
  GraftClock.previous.trans ((Nat.le_add_right _ _).trans GraftClock.improves)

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

theorem lowerGap : score^[bank] GraftClock.low < low := by
  have big : 3 ≤ bank := by have := VectorWidth.rich; have := VectorWidth.old; omega
  rw [equalIter]
  exact ((ScoreRun.rounded previous big).trans
    (PhaseBudget.rise.monotone improves)).trans_lt lower.1

theorem interval : GraftClock.low < low ∧ low ≤ FriedmanOrderBridge.TREE 3 ∧
    FriedmanOrderBridge.TREE 3 ≤ Fresh.high :=
  ⟨Refined.inflation.trans_lt lowerGap,lower.2,Fresh.bounds.1⟩

theorem separation :
    VectorGrowth.diag^[VectorGrowth.phases - 1] GraftWidth.bank < bank ∧
    score^[bank] GraftClock.low < low ∧ low ≤ FriedmanOrderBridge.TREE 3 ∧
    FriedmanOrderBridge.TREE 3 ≤ Fresh.high :=
  ⟨by rw [equalIter]; exact VectorWidth.surplus,lowerGap,lower.2,Fresh.bounds.1⟩

#check interval
#check separation
#print axioms funds
#print axioms oldCap
#print axioms possible
#print axioms pos
#print axioms improves
#print axioms early
#print axioms lower
#print axioms lowerGap
#print axioms interval
#print axioms separation
end TreeBounds.VectorClock
end
