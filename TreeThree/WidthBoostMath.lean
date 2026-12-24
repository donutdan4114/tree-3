import TreeThree.WidthBoostLevel
import TreeThree.WidthBoostPlan
import TreeThree.UpperShiftReplay

/-! A repeatable numerical lower bound for two consecutive Open
games. The depth itself can depend on the incoming allowance. -/
namespace TreeThree.WidthBoost
open GlobalExchange
open SafeGrowth (gain)
open GoucherRuns (weak)
open PureLevels (R)
open UpperShift (pay)
open MarkerGrowth (iterate)
open Hyper (op tax)
open DGoal (Safe)
open T5Wide (Open)

noncomputable def credit (x : Nat) := pay x + weak (pay x + (x-1))
noncomputable def replayCost (d : Nat) := tax d (EChain.tag 2) (d+1+3)
noncomputable def turns (x : Nat) := (x+credit x-(8+(pay x+1))) / replayCost (pay x)
noncomputable def replay (x : Nat) := iterate (op (pay x+1) (pay x) gain) (turns x) (pay x+1)
noncomputable def coreCount (x : Nat) := x + credit x + replay x - 1
noncomputable def jump (x : Nat) := coreCount x + weak (coreCount x)

variable {x : Nat}

theorem depth (large : 30 ≤ x) : x ≤ pay x := by
  have h := BoostNext.gainSteps Hyper.gainFast.1 SafeBound.large ((x-8)/3)
  have := SafeBound.large
  exact (show x ≤ iterate gain ((x-8)/3) SafeBound.base by omega).trans (Nat.le_max_left _ _)

theorem firstBlock (large : 30 ≤ x) : credit x ≤ peak x Open := by
  have a := UpperShift.funded (by omega : 8 ≤ x)
  have h := SafeCredit.extend (t:=x-1) (n:=pay x) (by rw [Nat.sub_add_cancel (by omega)]; exact a)
  rw [Nat.sub_add_cancel (by omega)] at h
  exact h

theorem fee {d : Nat} (lo : 20 ≤ d) : replayCost d ≤ 3*2^d := by
  have h := Hyper.seedCap d lo
  have : d < 2^d := Nat.lt_two_pow_self
  unfold replayCost tax
  unfold tax at h
  omega

theorem availableTurns (large : 30 ≤ x) : 2^(x-4) ≤ turns x := by
  have b := depth large
  have a := Spine.weakExp (pay x + (x-1)) (by omega)
  rw [Nat.pow_add,show x-1=x-4+3 by omega,Nat.pow_add] at a
  have c := Nat.mul_le_mul_right (2^(x-4)) (fee (d:=pay x) (by omega))
  rw [←Nat.mul_assoc (2^pay x),←show x-1=x-4+3 by omega] at a
  rw [turns,Nat.le_div_iff_mul_le (by
    have : 3 ≤ replayCost (pay x) := Hyper.smallTax ..
    omega),Nat.mul_comm]
  unfold credit
  rw [Nat.mul_assoc] at c
  omega

theorem secondBlock (large : 30 ≤ x) : replay x ≤ peak (x+credit x) Safe := by
  have h : 21 ≤ pay x+1 := by have := depth large; omega
  apply (global h (seed h) (by omega : pay x < pay x+1) (turns x)).trans
  apply FundingTail.peakMono
  have a := Nat.mul_div_le (x+credit x-(8+(pay x+1))) (replayCost (pay x))
  change 8+(pay x+1)+replayCost (pay x)*turns x ≤ x+credit x
  unfold turns credit at *
  omega

theorem loaded (large : 30 ≤ x) :
    jump x + 1 ≤ x + peak x Open + peak (x+peak x Open) Open := by
  have h := secondBlock large
  have a := SafeCredit.extend (t:=x+credit x-1) (n:=replay x)
    (by rw [Nat.sub_add_cancel (by omega)]; exact h)
  rw [Nat.sub_add_cancel (by omega),show replay x+(x+credit x-1)=coreCount x by
    unfold coreCount; omega] at a
  have b := firstBlock large
  have c := a.trans (FundingTail.peakMono Open (Nat.add_le_add_left b _))
  unfold jump
  have e : coreCount x + 1 = x+credit x+replay x := by unfold coreCount; omega
  omega

theorem marginAt (large : 30 ≤ x) {a : Nat} (le : a ≤ x) :
    pay x + R (4+pay x) a + 10 ≤ replay x := by
  have d := depth large
  have h : 20 ≤ pay x+1 := by omega
  have hi : 3 ≤ turns x := (show 3 ≤ 2^(x-4) by
    have : x-4 < 2^(x-4) := Nat.lt_two_pow_self
    omega).trans (availableTurns large)
  have step := reach (pay x+1) (pay x) h h (by omega : a ≤ pay x+1)
  have cap := BoostNext.forward (Hyper.fast h (pay x) Hyper.gainFast).1 h hi
  rw [PureLevels.identify]
  exact Nat.le_trans (by omega) (step.trans cap)

theorem margin (large : 30 ≤ x) :
    pay x + R (4+pay x) x + 10 ≤ replay x := marginAt large le_rfl

theorem gap (large : 30 ≤ x) : x + R (4+x) x < jump x := by
  have d := depth large
  have l := PureLevels.mono (Nat.add_le_add_left d 4) (by omega : 0 < x)
  have h := margin large
  unfold jump coreCount
  omega

#print axioms loaded
#print axioms margin
#print axioms gap
end TreeThree.WidthBoost
