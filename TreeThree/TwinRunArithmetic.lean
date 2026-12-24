import TreeThree.TwinRunTotal

/-! A fully arithmetic estimate. Two six-unit advances fund the
second tower diagonal and enough spare allowance for four one-colour
iterations per third diagonal. -/
namespace TreeThree.TwinRun
open FriedmanOrderBridge (TREE)
open GoucherRuns (weak weakGrow iterGrow)
open MarkerGrowth (iterate)
open PureLevels (R)
open WidthBoost (height)
open Repeated (climb)
open HyperCycles (tier)

def seed := R 2 422212465065968
def turns := R 4 seed
def fixedLow := iterate climb turns Repeated.fixedLow

/-- Reserve a second diagonal at an input twelve below the marker
argument, with enough room for all subsequent costs. -/
theorem seedMargin (x : Nat) (big : 20 ≤ x) :
    4*R 2 x + (x+14) + 4 ≤ weak (x+12) := by
  have a : R 2 x < tier (x+6) :=
    HyperCycles.climbsSix (by omega : 10 ≤ x) (HyperCycles.start (by omega))
  have b := HyperCycles.space (by omega : 10 ≤ x+6)
  rw [show x+6+6 = x+12 by omega] at b
  have c : ClockMath.ternary (x+12) ≤ tier (x+12) :=
    (ClockMath.binaryLarge _).1.trans (Bracket.grows _)
  have d := HyperCycles.cap (by omega : 10 ≤ x+12)
  have e := PureLevels.grows 2 x
  omega

theorem reserve : 4*seed + height + 4 ≤ count := by
  let x := height-14
  have lo : 20 ≤ x := by have := index; unfold x; omega
  have a := seedMargin x lo
  have u : x+14 = height := by have := index; unfold x; omega
  have v : x+12 = height-2 := by omega
  have e : x = 422212465065968 := by have := index; omega
  rw [u,v] at a
  exact (show seed = R 2 x by rw [e]; rfl).symm ▸ a

theorem fourthFits {x : Nat} (big : 20 ≤ x) :
    R 4 x ≤ iterate weak (4*x+2) x := by
  let z := iterate HyperFinal.grow (2*x) x
  have lo : 20 ≤ z := by
    have := iterGrow HyperFinal.grow HyperFinal.rise (2*x) x
    unfold z
    omega
  have h : R 4 x ≤ tier z :=
    HyperFinal.repeatThird (by omega : 10 ≤ x) (HyperCycles.start (by omega)) x
  have cap := h.trans (HyperCycles.cap (by omega))
  have le : R 4 x ≤ weak (weak z) := by
    have := PureGrowth.growWeak lo
    unfold HyperFinal.grow at this
    omega
  have prior : z ≤ iterate weak (4*x) x := by
    rw [show 4*x = 2*(2*x) by omega]
    exact PureGrowth.repeatGrow big (2*x)
  rw [SafeGrowth.plus]
  exact le.trans (iterateMono (le_refl 2) prior)

theorem seedBig : 20 ≤ seed :=
  Nat.le_trans (by decide : 20 ≤ 422212465065968) (PureLevels.grows _ _)

theorem arithmeticGap : WidthBoost.steps + turns ≤ steps := by
  have mass : count ≤ WidthBoost.length := by
    have h := iterGrow weak weakGrow height 0
    rw [WidthBoost.length,SafeGrowth.last]
    exact FundingTail.peakMono _ (Nat.add_le_add_right (by omega : height-2 ≤ iterate weak height 0) 1)
  have a := reserve
  apply Nat.le_trans _ gap
  exact Nat.add_le_add_left ((fourthFits seedBig).trans (iterateMono (by omega) (by omega))) _

theorem turnsBig : 20 ≤ turns := seedBig.trans (PureLevels.grows 4 _)

theorem symbolic : iterate climb turns Repeated.newLow < lower :=
  improves (by have := turnsBig; omega) arithmeticGap (by have := oldLarge; omega) le_rfl

private theorem previousPositive : 0 < Repeated.fixedLow :=
  Nat.lt_of_lt_of_le (by have := CapHeight.plenty; omega : 0 < CapHeight.rounds)
    (Repeated.grew CapHeight.rounds (CapHeight.rounds+1))

private theorem strict {x n : Nat} (pos : 0 < x) (steps : 0 < n) :
    x < iterate climb n x := by
  cases n with
  | zero => contradiction
  | succ n =>
    rw [iterate]
    have g := PureLevels.grows (4+x) x
    exact Nat.lt_of_lt_of_le (by unfold climb; omega) (Repeated.grew (climb x) n)

theorem fixedStrict : Repeated.fixedLow < fixedLow :=
  strict previousPositive (Nat.lt_of_lt_of_le (by decide : 0 < 20) turnsBig)

theorem arithmetic :
    Repeated.fixedLow < fixedLow ∧ fixedLow < lower ∧ lower ≤ TREE 3 := by
  exact ⟨fixedStrict,improves (Nat.lt_of_lt_of_le (by decide : 0 < 20) turnsBig)
    arithmeticGap previousPositive Repeated.floor.le,lowerBound⟩

#print axioms symbolic
#print axioms arithmetic
end TreeThree.TwinRun
