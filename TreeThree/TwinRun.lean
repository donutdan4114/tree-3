import TreeThree.TwinRunPlay
import TreeThree.WeakBlock

/-! The two markers at width three need not be paths. A one-colour
sequence at allowance height−1 gives weak(height−2) different stages.
Each stage plays another one-colour game in the third arm. -/
namespace TreeThree.TwinRun
open TreeResearch GlobalExchange
open FundingShapes (Bi)
open Band (Play)
open GoucherRuns (weak weakGrow)
open MarkerGrowth (iterate)
open WidthBoost (height Wide)

noncomputable def count := weak (height-2)
noncomputable def length := iterate weak count 4
noncomputable def steps := length/8

theorem index : height-2 = 422212465065980 := by
  rw [WidthBoost.height,WeakExact.value]

private theorem multiple (x : Nat) (h : 8 ≤ x) : 16*x ≤ 2^x := by
    induction x,h using Nat.le_induction with
    | base => decide
    | succ x _ ih => rw [Nat.pow_succ]; omega

theorem ample : 2*height+2 ≤ count := by
  have lo : 8 ≤ height-2 := by rw [index]; decide
  exact (show 2*height+2 ≤ 16*(height-2) by omega).trans
    ((multiple _ lo).trans (Spine.weakExp (height-2) (by omega)))

theorem start {p Y : Small.Bi} {w : Bi} (r : Shift.Order p Y w) :
    Play (Wide p Y w 3) 10 (2+weak 3+length) := by
  obtain ⟨ts,leg,_,sz⟩ := (peakSpec (height-2+1) (fun _ : Tree 1 => True)).1
  change ts.length = count at sz
  have pos : 0 < ts.length := by rw [sz]; have := ample; omega
  have fit : 4+6+2*(height-2+1) ≤ 10+(2+weak 3) := by unfold height; omega
  have play := replay r leg pos (by decide : 2 ≤ 4) fit
  rw [sz] at play
  exact afterFour r (WidthBoost.wideFour r) play

theorem iterateMono {a b x y : Nat} (le : a ≤ b) (init : x ≤ y) :
    iterate weak a x ≤ iterate weak b y :=
  (SafeGrowth.iterMono (g:=weak)
    (fun h => FundingTail.peakMono _ (Nat.add_le_add_right h 1)) a init).trans
      (SafeGrowth.iterSteps weakGrow le)

theorem gap : WidthBoost.steps +
    iterate weak (count-(height+2)) WidthBoost.length ≤ steps := by
  let z := iterate weak (count-1) 4
  have a := ample
  have prior : WidthBoost.length ≤ z :=
    iterateMono (by omega : height+1 ≤ count-1) (by decide : 0 ≤ 4)
  have credit : iterate weak (count-(height+2)) WidthBoost.length ≤ z := by
    rw [WidthBoost.length,←SafeGrowth.plus]
    exact iterateMono (by omega) (by decide)
  have lo : 8 ≤ z := by
    have h := GoucherRuns.iterGrow weak weakGrow (count-1) 4
    have := index
    unfold z
    omega
  have gain : 16*z ≤ weak z := by
    exact (multiple z lo).trans (Spine.weakExp z (by omega))
  have eq : length = weak z := by
    unfold length z
    exact (congrArg (fun n => iterate weak n 4) (show count=count-1+1 by omega)).trans
      (SafeGrowth.last weak (count-1) 4)
  rw [steps,eq,Nat.le_div_iff_mul_le (by decide)]
  unfold WidthBoost.steps
  omega

theorem growth : WidthBoost.steps + iterate weak height WidthBoost.steps ≤ steps :=
  Nat.le_trans (Nat.add_le_add_left (iterateMono (by have := ample; omega)
    (by unfold WidthBoost.steps; omega)) _) gap

#print axioms start
#print axioms gap
#print axioms growth
end TreeThree.TwinRun
