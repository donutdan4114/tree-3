import TreeThree.UpperShift
import TreeThree.PureFinal

/-! Fourteen iterations of the dummy-block recurrence already cover
the full projected lower bound. The certificate uses many more. -/
namespace TreeThree.UpperShift
open MarkerGrowth (iterate)
open SafeBound (base)
open SafeGrowth (gain)
open PureFinal (width side allowance)
open GoucherRuns (weak)
open HyperWindow (startU startV startW)
open ClockMath (closeMono closeLarge binary)

noncomputable def stage (n : Nat) := iterate step n 8

theorem high (i : Nat) : 8 ≤ stage i := SafeGrowth.iterSteps rise (Nat.zero_le _)

theorem phase (i : Nat) : stage (i+1) + 1 = stage i + pay (stage i) := by
  rw [stage,SafeGrowth.last]
  have lo := high i
  change step (stage i) + 1 = _
  unfold step
  omega

theorem bank (s : Nat) : SafeBoost.bank s ≤ pay s := Nat.le_max_left _ _

theorem scale (i : Nat) : 6 * stage i + 100 ≤ stage (i+1) := by
  have big := BoostNext.gainSteps Hyper.gainFast.1 SafeBound.large ((stage i-8)/3)
  have h : base + 20*((stage i-8)/3) ≤ pay (stage i) := big.trans (bank _)
  have := phase i
  have := SafeBoost.baseSize
  omega

theorem bankAt {s i : Nat} (le : s ≤ stage i) :
    SafeBoost.bank s ≤ pay (stage i) :=
  (SafeGrowth.iterSteps SafeGrowth.rise (x:=base)
    (by omega : (s-8)/3 ≤ (stage i-8)/3)).trans (bank _)

theorem lead : SafeBoost.early + width + 25 ≤ stage 5 := by
  have b : base ≤ stage 1 := by
    have := (show stage 1 + 1 = stage 0 + pay (stage 0) from phase 0)
    have := enough (stage 0)
    have := high 0
    omega
  have n := (show 6 * stage 1 + 100 ≤ stage 2 from scale 1)
  have s : SafeBoost.second ≤ pay (stage 2) := bankAt (by omega : 12+base ≤ stage 2)
  have a := (show stage 3 + 1 = stage 2 + pay (stage 2) from phase 2)
  have t : SafeBoost.third ≤ pay (stage 3) := bankAt (by omega : 16+base+SafeBoost.second ≤ stage 3)
  have c := (show stage 4 + 1 = stage 3 + pay (stage 3) from phase 3)
  have d := (show 6 * stage 4 + 100 ≤ stage 5 from scale 4)
  have w : width ≤ SafeBoost.second := by
    have big : 8 ≤ HighFan.count := by have := SafeBound.large; unfold base at this; omega
    have h : width ≤ weak HighFan.count := FundingTail.peakMono _ (by omega)
    exact h.trans ((Nat.le_add_left _ _).trans SafeBoost.amplified.le)
  unfold SafeBoost.early
  omega

theorem spend {x k i : Nat} (fit : 8 + 3*(x+k) ≤ stage i) :
    iterate gain k x ≤ pay (stage i) := by
  have lo : x ≤ iterate gain x base := by
    have := GoucherRuns.iterGrow gain SafeGrowth.rise x base
    omega
  have h := SafeGrowth.iterMono SafeGrowth.gainMono k lo
  rw [←SafeGrowth.plus] at h
  exact h.trans ((SafeGrowth.iterSteps SafeGrowth.rise
    (by omega : x+k ≤ (stage i-8)/3)).trans (bank _))

theorem weakAt {x i : Nat} (pos : 1 ≤ x) (fit : 11 + 3*x ≤ stage i) :
    weak x ≤ pay (stage i) :=
  (SafeGrowth.gainWeak x pos).trans (spend (k:=1) (i:=i) (x:=x) (by omega))

theorem sideAt : side + width + 24 ≤ stage 7 := by
  have := lead
  have := (show 6 * stage 5 + 100 ≤ stage 6 from scale 5)
  have h : side ≤ pay (stage 6) := spend (x:=SafeBoost.early) (k:=width/3) (by omega)
  have := (show stage 7 + 1 = stage 6 + pay (stage 6) from phase 6)
  omega

theorem loaded : allowance + width + 23 ≤ stage 9 := by
  have := sideAt
  have := (show 6 * stage 7 + 100 ≤ stage 8 from scale 7)
  have h := weakAt (i:=8) (by omega : 1 ≤ side+(9+width)) (by omega)
  have := (show stage 9 + 1 = stage 8 + pay (stage 8) from phase 8)
  unfold allowance
  omega

theorem colorStage : PureFinal.count ≤ stage 10 := by
  have enough := loaded
  have le : PureFinal.rounds ≤ (stage 9-8) / HyperBound.cost base := by
    rw [PureFinal.rounds,SafeBound.held]
    exact Nat.div_le_div_right (by omega)
  have k : iterate PureBudget.run PureFinal.rounds base ≤ pay (stage 9) :=
    (BoostNext.forward (Hyper.fast SafeBound.large base Hyper.gainFast).1 SafeBound.large le).trans
      (Nat.le_max_right _ _)
  have := (show stage 10 + 1 = stage 9 + pay (stage 9) from phase 9)
  unfold PureFinal.count
  omega

theorem budget : startU PureFinal.count ≤ PureFinal.count + weak PureFinal.count + 1 := by
  have large := PureFinal.large
  have lo : 8 ≤ PureFinal.count := by have := DiagonalNext.early; omega
  have old := HyperBridge.priorBudget large
  have low : Bracket.low ≤ DiagonalNext.uLow :=
    (show Bracket.low ≤ Window.floorAt DiagonalNext.count from
      (Nat.le_max_left _ _).trans (Nat.le_max_left _ _)).trans
        ((Nat.le_max_right _ _).trans (Nat.le_max_left _ _))
  have prev := HyperWindow.previous lo (Nat.lt_succ_self (PureFinal.count + weak PureFinal.count))
  have first : startV PureFinal.count ≤ Ternary.finish (startW PureFinal.count) :=
    Nat.max_le.mpr ⟨PhaseBounds.largePhase _,Nat.add_le_add_left
      (Ternary.floor (by unfold startW; omega)) _⟩
  have le := closeMono ((ClockMath.binaryMono first).trans (PhaseBounds.smallPhase _))
  have end_ : Cascade.close (binary (startV PureFinal.count)) ≤ PureFinal.count+1+weak PureFinal.count :=
    le.trans (Ternary.onward _)
  have := closeLarge (binary (startV PureFinal.count))
  refine Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨old.trans (by omega),
    prev.trans (Nat.max_le.mpr ⟨le_rfl, low.trans (old.trans (by omega))⟩)⟩,?_⟩
  exact (show binary (startV PureFinal.count) ≤ PureFinal.count+1+weak PureFinal.count by omega).trans_eq
    (Nat.add_right_comm _ _ _)


theorem combStage : startU PureFinal.count ≤ stage 12 := by
  have c := colorStage
  have := (show 6 * stage 10 + 100 ≤ stage 11 from scale 10)
  have pos : 1 ≤ PureFinal.count := by unfold PureFinal.count; omega
  have := weakAt (i:=11) pos (by omega)
  have := (show stage 12 + 1 = stage 11 + pay (stage 11) from phase 11)
  have := budget
  omega

theorem projected : PureFinal.lower ≤ stage 14 := by
  have pos : 10 ≤ startU PureFinal.count :=
    HyperWindow.initial.trans ((Nat.le_max_left _ _).trans (Nat.le_max_left _ _))
  have le := HyperBridge.scoreWeak pos (Nat.le_refl _)
  have := combStage
  have := (show 6 * stage 12 + 100 ≤ stage 13 from scale 12)
  have := weakAt (i:=13) (by omega : 1 ≤ startU PureFinal.count) (by omega)
  have := (show stage 14 + 1 = stage 13 + pay (stage 13) from phase 13)
  unfold PureFinal.lower
  omega

theorem gap : 4 * PureFinal.lower + 20 ≤ count := by
  have enough : stage 15 ≤ iterate step base 8 :=
    SafeGrowth.iterSteps rise (by have := SafeBound.large; omega : 15 ≤ base)
  have := projected
  have := (show 6 * stage 14 + 100 ≤ stage 15 from scale 14)
  unfold count
  omega

#print axioms projected
#print axioms gap
end TreeThree.UpperShift
