import TreeThree.HyperFinal

/-! A three-turn shift of the side game pays for four more complete
replays at seed depth. Control the projected old lower bound by the
first of those replays. -/
namespace TreeThree.PureBudget
open GlobalExchange
open GoucherRuns (weak weakGrow)
open MarkerGrowth (iterate)
open SafeGrowth (gain funds gainWeak)
open SafeBound (base held)
open SafeBoost (early credit)
open HyperBound (count cost)
open HyperCompare (reps)
open HyperWindow (startU startV startW)
open ClockMath (binary closeMono closeLarge)
open HyperFinal (current)

noncomputable def extra := 4 * cost base
noncomputable def run := Hyper.op base base gain
noncomputable def turns := reps (cost base)
noncomputable def raw := iterate run turns base

open HighFan (result prior) in
theorem reserve : 2^999 ≤ HighFan.count - 7 := by
  have h : 256 ≤ prior := HighFan.sizes.1.trans HighFan.sizes.2.1
  obtain ⟨a,b,c,d,e,f,g,_⟩ := HighFan.distance
  have big : 999 ≤ result := calc
    _ ≤ 2^10 := by decide
    _ ≤ 2^prior := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ prior * 2^prior := Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ result := a.le.trans (b.trans (c.trans (d.trans (e.trans (f.trans g)))))
  have exp := (Nat.pow_le_pow_right (by decide : 0 < 2) big).trans
    (Spine.weakExp result (by omega))
  unfold HighFan.count HighFan.length
  omega

theorem creditPlus : credit + extra ≤ gain early + weak (gain early+12) := by
  have h : base ≤ early := by unfold early; omega
  have size := SafeBound.large
  have add := Hyper.seedRich size early h
  have cap : cost base ≤ 2^base := Hyper.seedCap _ size
  have first : 2^base ≤ (2^base)^early := by
    simpa only [Nat.pow_one] using
      Nat.pow_le_pow_right (Nat.pow_pos (by decide : 0 < 2)) (by omega : 1 ≤ early)
  have mono : weak (early+9) ≤ weak (gain early+12) :=
    FundingTail.peakMono _ (by have := funds (size.trans h); omega)
  have := funds (size.trans h)
  unfold credit extra
  omega

theorem steps : base + 20*turns ≤ raw :=
  BoostNext.gainSteps (Hyper.fast SafeBound.large base Hyper.gainFast).1 SafeBound.large turns

private theorem scale {x : Nat} (pos : 1 ≤ x) :
    2^base * x ≤ (2^base)^x := by
  have first : x ≤ 2^(x-1) := by have := Nat.lt_two_pow_self (n:=x-1); omega
  have two : 2 ≤ 2^base := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) (by have := SafeBound.large; omega : 1 ≤ base)
  have more := first.trans (Nat.pow_le_pow_left two (x-1))
  have mul := Nat.mul_le_mul_left (2^base) more
  rw [←pow_succ',Nat.sub_add_cancel pos] at mul
  exact mul

theorem seed : count ≤ gain raw := by
  have lo := SafeBound.large
  have st := steps
  have h : 7+credit < cost base * (turns+1) := by
    rw [turns,reps,held,Nat.mul_add,Nat.mul_one]
    have := Nat.mod_lt (7+credit) (show 0 < cost base from Hyper.seedPos _)
    have := Nat.mod_add_div (7+credit) (cost base)
    omega
  have b := h.trans_le ((Nat.mul_le_mul (show cost base ≤ 2^base from Hyper.seedCap _ lo)
    (by omega : turns+1 ≤ raw)).trans (scale (by omega : 1 ≤ raw)))
  have cap := Hyper.seedRich lo raw (by omega)
  have c := funds (show 20 ≤ raw by omega)
  change 14 + credit + raw ≤ gain raw
  omega

theorem budget : startU count ≤ count + weak count + 1 := by
  have large := HyperBound.large
  have lo : 8 ≤ count := by have := DiagonalNext.early; omega
  have old := HyperBridge.priorBudget large
  have low : Bracket.low ≤ DiagonalNext.uLow :=
    (show Bracket.low ≤ Window.floorAt DiagonalNext.count from
      (Nat.le_max_left _ _).trans (Nat.le_max_left _ _)).trans
        ((Nat.le_max_right _ _).trans (Nat.le_max_left _ _))
  have prev := HyperWindow.previous lo (Nat.lt_succ_self (count + weak count))
  have first : startV count ≤ Ternary.finish (startW count) :=
    Nat.max_le.mpr ⟨PhaseBounds.largePhase _,Nat.add_le_add_left
      (Ternary.floor (by unfold startW; omega)) _⟩
  have le := closeMono ((ClockMath.binaryMono first).trans (PhaseBounds.smallPhase _))
  have end_ : Cascade.close (binary (startV count)) ≤ count+1+weak count :=
    le.trans (Ternary.onward _)
  have := closeLarge (binary (startV count))
  refine Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨old.trans (by omega),
    prev.trans (Nat.max_le.mpr ⟨le_rfl, low.trans (old.trans (by omega))⟩)⟩,?_⟩
  exact (show binary (startV count) ≤ count+1+weak count by omega).trans_eq
    (Nat.add_right_comm _ _ _)

private theorem add {x y : Nat} (large : 20 ≤ x) (fit : x ≤ y) :
    x + weak x + 1 ≤ gain (gain y) := by
  have a := gainWeak x (by omega)
  have b := SafeGrowth.gainMono fit
  have := funds (show 20 ≤ y by omega)
  have := funds (show 20 ≤ gain y by omega)
  omega

private theorem toRun {x y z : Nat} (a : z < x + weak x)
    (b : x + weak x + 1 ≤ gain (gain (gain (gain (gain y))))) :
    z ≤ iterate gain 5 y := a.le.trans ((Nat.le_succ _).trans b)

theorem paid : current ≤ iterate run (turns+1) base := by
  have lo : 20 ≤ count := by have := HyperBound.gap; omega
  have b := budget.trans (add lo seed)
  have hi : 10 ≤ startU count := HyperWindow.initial.trans ((Nat.le_max_left _ _).trans (Nat.le_max_left _ _))
  have now := HyperBridge.scoreWeak hi (Nat.le_refl _)
  have cap := add (x:=startU count) (by
    have := HyperWindow.nextBudget HyperBound.large
    have := HyperBound.gap
    have bound := HyperWindow.initial
    have := ClockMath.closeLarge DiagonalNext.uLow
    rw [←ExtraCap.scoreClose (by omega)] at this
    omega) b
  have r : 20 ≤ raw := SafeBound.large.trans ((Nat.le_add_right _ _).trans steps)
  rw [SafeGrowth.last]
  have le : current ≤ iterate gain 5 raw := toRun (y:=raw) now cap
  have lift := BoostNext.forward Hyper.gainFast.1 r (by decide : 5 ≤ 18)
  exact le.trans (lift.trans (Hyper.advances SafeBound.large base Hyper.gainFast r))

end TreeThree.PureBudget
