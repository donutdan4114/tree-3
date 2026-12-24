import TreeThree.PureBudget
import TreeThree.PureLevels
import TreeThree.WidePure

/-! Spend the new width-two block twice, first in the common side
game and then on further seed-depth replays in the final blue block. -/
namespace TreeThree.PureFinal
open GlobalExchange
open GoucherRuns (weak)
open MarkerGrowth (iterate)
open SafeGrowth (gain)
open SafeBound (base hold held)
open SafeBoost (early credit)
open HyperBound (cost)
open PureBudget (run turns extra)
open HyperFinal (current)
open PureLevels (level)
open Bracket (score)
open FriedmanOrderBridge (TREE)

noncomputable def width := weak 8
noncomputable def side := iterate gain (width/3) early
noncomputable def allowance := side + weak (side+(9+width))
noncomputable def rounds := hold ((7+width+allowance) / cost base)
noncomputable def count := 14 + width + allowance + iterate run rounds base
noncomputable def lower := score (HyperWindow.startU count)

theorem room : 3 ≤ width := (by decide : 3 ≤ 8).trans (GoucherRuns.weakGrow 8).le

theorem loaded : allowance ≤ peak (10+width) T5Wide.Open := by
  have positive : 0 < early := by have := SafeBound.large; unfold early; omega
  have bought : side ≤ peak (9+width+1) DGoal.Safe :=
    (SafeGrowth.repeatGain positive SafeBoost.first (width/3)).trans
      (FundingTail.peakMono _ (by omega))
  have h := SafeCredit.extend (t:=9+width) bought
  rw [show 9+width+1=10+width by omega] at h
  exact h

theorem extraTurns : turns+4 ≤ rounds := by
  have first : gain early ≤ side :=
    SafeGrowth.iterSteps (x:=early) SafeGrowth.rise
      (by have := room; omega : 1 ≤ width/3)
  have more : weak (gain early+12) ≤ weak (side+(9+width)) :=
    FundingTail.peakMono _ (by have := room; omega)
  have step := PureBudget.creditPlus
  have bank : credit + 4*cost base ≤ allowance := step.trans (Nat.add_le_add first more)
  have pos : 0 < cost base := Hyper.seedPos _
  rw [rounds,held,PureBudget.turns,HyperCompare.reps,held,Nat.le_div_iff_mul_le pos]
  rw [Nat.add_mul]
  have := Nat.div_mul_le_self (7+credit) (cost base)
  omega

theorem both : count+1 ≤ 5 + min (DFour.residual DGoal.F) (DFour.residual DGoal.L) := by
  have cap := WidePure.wide (k:=width) (Nat.le_refl _) loaded
  have play := Hyper.global SafeBound.large SafeSeed.seed (Nat.le_refl _) rounds
  have fit : 8+cost base*rounds ≤ 15+width+allowance := by
    rw [rounds,held]
    have := Nat.mul_div_le (7+width+allowance) (cost base)
    omega
  have tail : iterate run rounds base ≤ peak (15+width+allowance) DGoal.Safe :=
    play.trans (FundingTail.peakMono _ fit)
  unfold count
  omega

theorem colour : count+1 ≤ FundingTail.W := SafeBound.clock (k:=count) both

theorem direct : count + weak count ≤ TREE 3 := SafeBound.finish (k:=count) colour

theorem distance : current + level base current + 10 ≤ count := by
  let y := iterate run (turns+1) base
  have lo : 20 ≤ y :=
    SafeBound.large.trans ((Nat.le_add_right _ _).trans
      (BoostNext.gainSteps (Hyper.fast SafeBound.large base Hyper.gainFast).1
        SafeBound.large (turns+1)))
  have le : current ≤ y := PureBudget.paid
  have reach : y + level base current + 10 ≤ iterate run 3 y := PureLevels.reach base lo le
  have extra : turns+1+3 ≤ rounds := extraTurns
  have more := BoostNext.forward (Hyper.fast SafeBound.large base Hyper.gainFast).1
    SafeBound.large extra
  rw [SafeGrowth.plus] at more
  exact (Nat.add_le_add_right (Nat.add_le_add_right le _) _).trans
    (reach.trans (more.trans (Nat.le_add_left _ _)))

theorem large : DiagonalNext.count + weak DiagonalNext.count < count := by
  have h := HyperFinal.projection.1
  have := distance
  have := HyperBound.large
  omega

theorem projection : count + weak count ≤ lower ∧ lower ≤ TREE 3 := by
  obtain ⟨_,_,_,a,_,b⟩ := HyperWindow.project large colour
  exact ⟨a,b⟩

theorem interval :
    current + level base current < lower ∧ lower ≤ TREE 3 ∧
    TREE 3 ≤ CapIter.ceiling CapHeight.rounds ∧
    iterate CapIter.diagonal CapHeight.rounds (CapIter.ceiling CapHeight.rounds) <
      score ExtraCap.refined ∧ score ExtraCap.refined < score FourLabels.top := by
  obtain ⟨lo,hi⟩ := projection
  have := distance
  exact ⟨by omega,hi,CapFinal.interval.2.2⟩

/-- The lower bound also beats a comparison using a fixed, explicit
depth, without referring to the large seed in the level index. -/
theorem fixed :
    current + PureLevels.R (4+2^999) current < lower ∧ lower ≤ TREE 3 := by
  have reserve : 2^999 ≤ base := PureBudget.reserve
  have big : 0 < current := by have := HyperFinal.projection.1; have := HyperBound.gap; omega
  have h := PureLevels.mono (Nat.add_le_add_left reserve 4) big
  rw [PureLevels.identify base] at h
  exact ⟨(Nat.add_le_add_left h _).trans_lt interval.1,projection.2⟩

#print axioms fixed
#print axioms loaded
#print axioms extraTurns
#print axioms distance
#print axioms both
#print axioms interval
end TreeThree.PureFinal
