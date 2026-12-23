import TreeThree.HyperBridge
import TreeThree.HyperBound
import TreeThree.HyperSpread
import TreeThree.HyperCycles

/-! Repeat the tower operation diagonally four times. Even with the
preceding projected lower bound as its input, this is strictly less
than the new projected score. The upper endpoint is unchanged. -/
namespace TreeThree.HyperFinal
open Bracket (score)
open GoucherRuns (weak)
open SafeGrowth (last)
open SafeBound (base)
open HyperBound (cost count)
open HyperCycles (second tier start tierMono)
open HyperWindow (startU startV)
open MarkerGrowth (iterate)
open FriedmanOrderBridge (TREE)

def third (x : Nat) := iterate second x x
def fourth (x : Nat) := iterate third x x
noncomputable def grow (x : Nat) := x + weak x + 10
local notation "old" => (score DiagonalNext.uLow)
noncomputable def current := score (startU count)
local notation "middle" => (HyperCompare.count 144 64991)

theorem rise (x : Nat) : x < grow x := by unfold grow; omega

theorem step {x y : Nat} (lo : 10 ≤ y) (fit : x ≤ tier y) (r : Nat) :
    iterate second r x ≤ tier (y+6*r) := by
  induction r with
  | zero => simpa [iterate] using fit
  | succ r ih =>
    rw [last,Nat.mul_succ,←Nat.add_assoc]
    exact (HyperCycles.climbsSix (by omega) ih).le

private theorem plenty {x : Nat} (lo : 10 ≤ x) : 6*x ≤ weak x := by
  apply Nat.le_trans _ (Spine.weakExp _ (by omega))
  induction x,lo using Nat.le_induction with
  | base => decide
  | succ x hx ih => rw [Nat.pow_succ]; omega

theorem move {x y : Nat} (lo : 10 ≤ y) (fit : x ≤ tier y) :
    third x ≤ tier (grow (grow y)) := by
  have cap := fit.trans (HyperCycles.cap lo)
  have a : x ≤ grow y := by unfold grow; omega
  have b := plenty (show 10 ≤ grow y by have := rise y; omega)
  have c : y+6*x ≤ grow (grow y) := by
    have := rise y
    conv => rhs; rw [grow]
    omega
  exact (step lo fit x).trans (tierMono c)

theorem repeatThird {x y : Nat} (lo : 10 ≤ y) (fit : x ≤ tier y) (r : Nat) :
    iterate third r x ≤ tier (iterate grow (2*r) y) := by
  induction r with
  | zero => simpa [iterate] using fit
  | succ r ih =>
    have big : 10 ≤ iterate grow (2*r) y := by
      have := GoucherRuns.iterGrow grow rise (2*r) y
      omega
    rw [last,Nat.mul_succ,show 2*r+2=2*r+1+1 from rfl,last grow,last grow]
    exact move big ih

theorem room : 2*old ≤ middle := by
  exact (Nat.mul_le_mul_left 2 (HyperBridge.single HyperCompare.third).le).trans HyperCompare.twice

theorem spread : 4 * iterate grow (2*old) middle ≤ count := by
  have aux {r : Nat} (h : r ≤ middle) : 4 * iterate grow r middle ≤ count :=
    HyperCompare.spreadTo (e:=cost base) (r:=r)
      (Hyper.seedPos base) (Hyper.seedCap base SafeBound.large) h
  exact aux room

theorem direct : fourth old < count + weak count := by
  have pos : 10 ≤ old := HyperWindow.initial.trans (Bracket.grows _)
  have fit : old ≤ middle := by have := room; omega
  have lo := pos.trans fit
  have a := repeatThird lo (fit.trans (start lo)) old
  let z := iterate grow (2*old) middle
  have l : 10 ≤ z := by
    have := GoucherRuns.iterGrow grow rise (2*old) middle
    unfold z
    omega
  have h : fourth old ≤ z + weak z := a.trans (HyperCycles.cap l)
  have lt : z < count := by have : 4*z ≤ count := spread; omega
  have m : weak z ≤ weak count := FundingTail.peakMono _ (Nat.add_le_add_right lt.le _)
  omega

theorem projection : count + weak count ≤ current ∧ current ≤ TREE 3 := by
  obtain ⟨_,_,_,a,_,b⟩ := HyperWindow.project HyperBound.large HyperBound.colour
  exact ⟨a,b⟩

theorem secondBound : second old < current := by
  unfold current second
  exact HyperWindow.many HyperBound.large (HyperBridge.covers HyperBound.large)

theorem many : iterate CapIter.diagonal (startV count / 8) old < current :=
  HyperWindow.many HyperBound.large (Nat.mul_div_le _ _)

theorem interval :
    fourth old < current ∧ current ≤ TREE 3 ∧ TREE 3 ≤ CapIter.ceiling CapHeight.rounds ∧
    iterate CapIter.diagonal CapHeight.rounds (CapIter.ceiling CapHeight.rounds) <
      score ExtraCap.refined ∧ score ExtraCap.refined < score FourLabels.top :=
  ⟨direct.trans_le projection.1,projection.2,CapFinal.interval.2.2⟩

#print axioms direct
#print axioms projection
#print axioms many
#print axioms interval
end TreeThree.HyperFinal
