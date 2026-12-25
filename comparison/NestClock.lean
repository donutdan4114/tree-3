import ShiftClock
import TreeThree.NestWidth

/-! Compare the new rounded lower bound directly to the previous
one and retain the two independent upper estimates. -/
noncomputable section
namespace TreeBounds.NestClock
open Function TreeThree
open TreeThree.Bracket (score last)
open PhaseBudget (width clock start finish family)
open NestWidth (bank)
open GlobalExchange (peak)

def limit := Ladder.funded (9+60*bank)
def cap := Compare.best Cube.gain limit
def base := max NestWidth.extend (5+60*bank+cap)
def low := score (last (finish base)+1)

theorem funds : VectorClock.limit ≤ limit := by
  have aux {b w : ℕ} (h : 64*w ≤ b) :
      Ladder.funded (9+60*w) ≤ Ladder.funded (9+60*b) := by
    unfold Ladder.funded
    omega
  exact aux NestWidth.rich

theorem pos : 0 < VectorClock.limit := VectorClock.pos.trans_le VectorClock.funds

theorem oldCap : VectorClock.cap ≤ cap := by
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
    a NestWidth.reserve (pos.trans_le funds) fit
  obtain ⟨xs,ok,bad,big,enc⟩ := Cube.engine.simulation hx cost
  exact big.trans_le (LocalCarrier.map ok bad enc)

theorem improves : VectorClock.base+4*bank ≤ base := by
  have step {b w c d l m : ℕ} (r : 64*w ≤ b) (s : c ≤ d) (g : l+4*b ≤ m) :
      max l (5+60*w+c)+4*b ≤ max m (5+60*b+d) := by omega
  exact step NestWidth.rich oldCap NestWidth.localGap

theorem early : base < clock := by
  obtain ⟨x,h,fit,e⟩ := Compare.attained Cube.gain (pos.trans_le funds)
  have good : cap < peak start family := e.trans_lt (possible h fit)
  have aux {b w c v : ℕ} (r : 64*b ≤ w) (h : c < v) : 5+60*b+c < 5+(w+v) := by omega
  exact max_lt NestWidth.capacity (aux NestWidth.reserve good)

theorem previous : 30 ≤ VectorClock.base :=
  VectorClock.previous.trans ((Nat.le_add_right _ _).trans VectorClock.improves)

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

theorem lowerGap : score^[bank] VectorClock.low < low := by
  have big : 3 ≤ bank := by have := NestWidth.rich; have := NestWidth.old; omega
  rw [equalIter]
  exact ((ScoreRun.rounded previous big).trans
    (PhaseBudget.rise.monotone improves)).trans_lt lower.1

theorem interval : VectorClock.low < low ∧ low ≤ FriedmanOrderBridge.TREE 3 ∧
    FriedmanOrderBridge.TREE 3 ≤ ShiftClock.high :=
  ⟨Refined.inflation.trans_lt lowerGap,lower.2,ShiftClock.gap.1⟩

theorem separation :
    NestGrowth.phi^[NestRun.phases - 1] VectorWidth.bank < bank ∧
    score^[bank] VectorClock.low < low ∧ low ≤ FriedmanOrderBridge.TREE 3 ∧
    FriedmanOrderBridge.TREE 3 ≤ ShiftClock.high ∧ score^[ShiftClock.high] ShiftClock.high ≤ Fresh.high :=
  ⟨by rw [equalIter]; exact NestWidth.surplus,lowerGap,lower.2,ShiftClock.gap.1,ShiftClock.gap.2.2⟩

#check interval
#check separation
#print axioms funds
#print axioms oldCap
#print axioms possible
#print axioms pos
#print axioms improves
#print axioms early
#print axioms previous
#print axioms lower
#print axioms lowerGap
#print axioms interval
#print axioms separation
end TreeBounds.NestClock
end
