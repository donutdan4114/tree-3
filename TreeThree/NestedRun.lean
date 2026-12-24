import TreeThree.NestedRunPlay

/-! Compare the nested construction with the preceding total lower
bound. Two outer blocks pay for the old count, and one final block
turns a length into the number of available pairs of width-two stages. -/
namespace TreeThree.NestedRun
open FriedmanOrderBridge (TREE)
open GoucherRuns (weak weakGrow)
open MarkerGrowth (iterate)
open Repeated (climb)

noncomputable def lower := iterate WidthBoost.jump (steps+1) PureFinal.lower

theorem mono : Monotone gain := fun _ _ h => TwinRun.iterateMono h h

theorem ahead (x : Nat) (pos : 1 ≤ x) : weak x ≤ gain x :=
  SafeGrowth.iterSteps weakGrow pos

theorem iter (n : Nat) {x y : Nat} (le : x ≤ y) :
    iterate gain n x ≤ iterate gain n y := SafeGrowth.iterMono (fun h => mono h) n le

theorem raise {n m x : Nat} (le : n ≤ m) :
    iterate gain n x ≤ iterate gain m x := by
  induction m,le using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    rw [SafeGrowth.last]
    exact ih.trans (rising _)

theorem ample : 281474976710640 < count := weakGrow _

theorem first : TwinRun.count ≤ gain 12 := by
  have a : weak 3 ≤ weak 12 := FundingTail.peakMono _ (by decide : 3+1 ≤ 12+1)
  have b : WidthBoost.height-2 ≤ weak 12 := by
    rw [WeakExact.value] at a
    rw [TwinRun.index]
    omega
  exact TwinRun.iterateMono (x:=12) (y:=12) (a:=2) (b:=12) (by decide) le_rfl |>.trans'
    (show weak (WidthBoost.height-2) ≤ weak (weak 12) from
      FundingTail.peakMono _ (Nat.add_le_add_right b 1))

theorem previous : TwinRun.length ≤ iterate gain 2 12 :=
  TwinRun.iterateMono first (by have := rising 12; omega : 4 ≤ gain 12)

private theorem room (x : Nat) (lo : 8 ≤ x) : 16*x ≤ gain x := by
  refine Nat.le_trans ?_ ((Spine.weakExp x (by omega)).trans (ahead x (by omega)))
  induction x,lo using Nat.le_induction with
  | base => decide
  | succ x _ ih => rw [Nat.pow_succ]; omega

theorem gap : TwinRun.steps + iterate gain (count-3) TwinRun.length ≤ steps := by
  let z := iterate gain (count-1) 12
  have pos := ample
  have a : TwinRun.length ≤ z := previous.trans (raise (by omega))
  have b : iterate gain (count-3) TwinRun.length ≤ z := by
    apply Nat.le_trans (iter _ previous)
    rw [←SafeGrowth.plus]
    exact raise (by omega)
  have big : 8 ≤ z := (show 8 ≤ iterate gain 0 12 by decide).trans (raise (Nat.zero_le _))
  have c := room z big
  have eq : length = gain z := by
    unfold length z
    exact (congrArg (fun n => iterate gain n 12) (show count=count-1+1 by omega)).trans
      (SafeGrowth.last gain (count-1) 12)
  rw [steps,eq,Nat.le_div_iff_mul_le (by decide)]
  unfold TwinRun.steps
  omega

theorem lowerBound : lower ≤ TREE 3 := by
  apply TwinRun.finish (k:=steps) UpperGhost.order (start UpperGhost.order)
  have a := TwinRun.lengthLarge.trans (previous.trans (raise (by have := ample; omega : 2 ≤ count)))
  have := WidthBoost.nine
  unfold length steps
  unfold length
  omega

theorem oldLarge : 30 ≤ TwinRun.lower :=
  Repeated.bottom.trans (Repeated.jumps Repeated.bottom (TwinRun.steps+1))

theorem improves {a b : Nat} (pos : 0 < a) (le : TwinRun.steps+a ≤ steps)
    (init : 0 < b) (cap : b ≤ TwinRun.lower) : iterate climb a b < lower := by
  let n := steps - TwinRun.steps
  have eq : lower = iterate WidthBoost.jump n TwinRun.lower := by
    unfold lower TwinRun.lower
    rw [←SafeGrowth.plus,show TwinRun.steps+1+n = steps+1 by unfold n; omega]
  have h := Repeated.follow init oldLarge cap (show a-1 ≤ n-1 by unfold n; omega)
  rw [Nat.sub_add_cancel pos,Nat.sub_add_cancel (show 1 ≤ n by unfold n; omega)] at h
  rwa [eq]

theorem previousPositive : 12 ≤ TwinRun.length := by
  have := GoucherRuns.iterGrow weak weakGrow TwinRun.count 4
  have := TwinRun.ample
  have := TwinRun.index
  unfold TwinRun.length
  omega

theorem comparison :
    iterate climb (iterate gain (count-3) TwinRun.length) TwinRun.lower < lower ∧
    lower ≤ TREE 3 := by
  have h : 0 < iterate gain (count-3) TwinRun.length :=
    Nat.lt_of_lt_of_le (by have := previousPositive; omega : 0 < TwinRun.length)
      (raise (n:=0) (Nat.zero_le _))
  exact ⟨improves h gap (by have := oldLarge; omega) le_rfl,lowerBound⟩

#print axioms comparison
end TreeThree.NestedRun
