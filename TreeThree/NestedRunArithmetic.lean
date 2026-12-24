import TreeThree.NestedRun

/-! Two nested blocks at a changing input suffice for one application
of R₄. Charging pairs of them gives a fifth-diagonal iteration count. -/
namespace TreeThree.NestedRun
open FriedmanOrderBridge (TREE)
open MarkerGrowth (iterate)
open Repeated (climb)
open PureLevels (R)

def seed := R 2 281474976710628
def turns := R 5 seed
def fixedLow := iterate climb turns TwinRun.fixedLow

theorem double {x y : Nat} (lo : 20 ≤ y) (le : x ≤ y) :
    R 4 x ≤ gain (gain y) := by
  have h : y + R 4 x + 10 ≤ SafeGrowth.gain (SafeGrowth.gain y) :=
    PureGrowth.growthAt lo le
  have a : SafeGrowth.gain y ≤ gain y := TwinRun.iterateMono le_rfl (by omega)
  exact Nat.le_trans (by omega : R 4 x ≤ SafeGrowth.gain (SafeGrowth.gain y))
    (TwinRun.iterateMono a (by have := rising y; omega))

theorem fifth {x y : Nat} (lo : 20 ≤ y) (le : x ≤ y) (n : Nat) :
    iterate (R 4) n x ≤ iterate gain (2*n) y := by
  induction n with
  | zero => exact le
  | succ n ih =>
    rw [SafeGrowth.last,Nat.mul_succ,SafeGrowth.plus]
    have h : y ≤ iterate gain (2*n) y := raise (n:=0) (Nat.zero_le _)
    exact double (lo.trans h) ih

theorem seedBig : 20 ≤ seed :=
  Nat.le_trans (by decide : 20 ≤ 281474976710628) (PureLevels.grows 2 _)

private theorem payment (x y s : Nat) (big : 20 ≤ x) (eq : x+12=y) (h : R 2 x = s) :
    2*s+3 ≤ GoucherRuns.weak y := by
  rw [←eq,←h]
  have h := TwinRun.seedMargin x big
  omega

theorem reserve : 2*seed+3 ≤ count := by
  exact payment 281474976710628 281474976710640 seed (by decide) (by decide) rfl

theorem seedFits : seed ≤ TwinRun.length := by
  have a : count ≤ TwinRun.count := by
    rw [count,TwinRun.count,TwinRun.index]
    exact FundingTail.peakMono _ (by decide : 281474976710640+1 ≤ 422212465065980+1)
  have b := GoucherRuns.iterGrow GoucherRuns.weak GoucherRuns.weakGrow TwinRun.count 4
  have h := reserve
  unfold TwinRun.length
  omega

theorem arithmeticGap : TwinRun.steps + turns ≤ steps := by
  have h : turns ≤ iterate gain (2*seed) TwinRun.length :=
    fifth (seedBig.trans seedFits) seedFits seed
  have := reserve
  exact Nat.le_trans (Nat.add_le_add_left (h.trans (raise (by omega))) _) gap

theorem turnsPositive : 0 < turns :=
  Nat.lt_of_lt_of_le (by decide : 0 < 20) (seedBig.trans (PureLevels.grows 5 _))

theorem symbolic : iterate climb turns TwinRun.lower < lower :=
  improves turnsPositive arithmeticGap (by have := oldLarge; omega) le_rfl

private theorem strict {x n : Nat} (pos : 0 < x) (steps : 0 < n) :
    x < iterate climb n x := by
  cases n with
  | zero => contradiction
  | succ n =>
    rw [iterate]
    have g := PureLevels.grows (4+x) x
    exact Nat.lt_of_lt_of_le (by unfold climb; omega) (Repeated.grew (climb x) n)

theorem arithmetic :
    TwinRun.fixedLow < fixedLow ∧ fixedLow < lower ∧ lower ≤ TREE 3 := by
  have pos : 0 < TwinRun.fixedLow := Nat.zero_le _ |>.trans_lt TwinRun.fixedStrict
  exact ⟨strict pos turnsPositive,improves turnsPositive arithmeticGap pos
    TwinRun.arithmetic.2.1.le,lowerBound⟩

#print axioms symbolic
#print axioms arithmetic
end TreeThree.NestedRun
