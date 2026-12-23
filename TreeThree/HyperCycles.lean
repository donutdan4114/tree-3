import TreeThree.HyperWindow

/-! Six units of extra allowance advance a second diagonal. The first
three yield the current score inside the ternary recurrence. The next
three more than cover the cost of one diagonal per unit of that score. -/
namespace TreeThree.HyperCycles
open ClockMath (ternary binary ternaryMono binaryMono ternaryLarge binaryLarge closeMono)
open MarkerGrowth (iterate)
open CapIter (diagonal)
open Bracket (score)
open GoucherRuns (weak)

def second (x : Nat) := iterate diagonal x x

def tier (y : Nat) := score (binary (ternary y))

theorem tierMono : Monotone tier := fun _ _ h => Bracket.mono (binaryMono (ternaryMono h))

theorem start {y : Nat} (lo : 10 ≤ y) : y ≤ tier y :=
  ((ternaryLarge y).2 (by omega)).le.trans ((binaryLarge _).1.trans (Bracket.grows _))

theorem cap {y : Nat} (lo : 10 ≤ y) : tier y ≤ y + weak y := by
  have lower := lo.trans ((ternaryLarge y).1.trans (binaryLarge _).1)
  have lim : binary (ternary y) ≤ LowFork.finish (Ternary.finish y) :=
    (binaryMono (PhaseBounds.largePhase y)).trans (PhaseBounds.smallPhase _)
  have h : Cascade.close (binary (ternary y)) ≤ y + weak y :=
    (closeMono lim).trans ((Ternary.onward y).trans
      (Nat.add_le_add_left (FundingTail.peakMono _ (Nat.le_succ y)) _))
  rw [←ExtraCap.scoreClose (by omega)] at h
  exact (Nat.le_succ _).trans h

private theorem unroll {y : Nat} (pos : 0 < y) :
    ternary (y+3) = 3 + Cascade.close (binary (ternary y)) := by
  conv => lhs; rw [ClockMath.ternary,ClockMath.nest,if_pos (by omega),Nat.add_sub_cancel]
  rfl

theorem next {y : Nat} (lo : 10 ≤ y) : ternary (y+3) = tier y + 4 := by
  have := lo.trans ((ternaryLarge y).1.trans (binaryLarge _).1)
  rw [unroll (by omega),←ExtraCap.scoreClose (by omega),tier]
  omega

theorem space {y : Nat} (lo : 10 ≤ y) : 16*tier y < ternary (y+6) := by
  have eq : ternary (y+6) = 3 + Cascade.close (binary (tier y+4)) := by
    rw [show y+6 = y+3+3 by omega,unroll (by omega),next lo]
  have power := (MarkerGrowth.closePow (by omega : 4 ≤ tier y+4)).trans
    (closeMono (binaryLarge _).1)
  rw [Nat.pow_add,show 2^4=16 by decide] at power
  have : tier y < 2^(tier y) := Nat.lt_two_pow_self
  omega

theorem climbsSix {x y : Nat} (lo : 10 ≤ y) (fit : x ≤ tier y) : second x < tier (y+6) := by
  have a := (binaryLarge (ternary y)).1
  have e := Bracket.grows (binary (ternary y))
  change binary (ternary y) ≤ tier y at e
  have big := lo.trans (ternaryLarge y).1
  have ample := space lo
  have top := (binaryLarge (ternary (y+6))).1
  have base : binary (ternary y) < binary (ternary (y+6)) := by omega
  have room : ternary y + 4*x ≤ ternary (y+6) := by omega
  have jump := HyperWindow.iterateBound (big.trans a) (by omega : 0 < ternary y)
    (Nat.le_refl _) base (Nat.le_refl _) room
  exact (SafeGrowth.iterMono (g:=diagonal) (fun h => CapIter.diagonalMono h) x fit).trans_lt jump

theorem climbs {x y : Nat} (lo : 10 ≤ y) (fit : x ≤ tier y) : second x < tier (y+12) :=
  (climbsSix lo fit).trans_le (tierMono (by omega))

#print axioms tierMono
#print axioms start
#print axioms cap
#print axioms next
#print axioms space
#print axioms climbsSix
#print axioms climbs
end TreeThree.HyperCycles
