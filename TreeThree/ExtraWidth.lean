import TreeThree.PhaseBudget

/-! Trade part of the initial seed for more rows. One weak game
restores the old seed. The extra rows fund more jumps in the
two-branch stage. -/
namespace TreeThree.ExtraWidth
open TreeResearch GlobalExchange
open PhaseBudget (width boost clock start single bonus finish)
open Trio (initial middle thick wide quota extra)
open MarkerGrowth (iterate)
open GoucherRuns (weak weakGrow)
open WidthBoost (jump)

noncomputable def turns := quota / 4 - 5
noncomputable def bank := iterate weak turns width
noncomputable def extend := iterate jump (4*bank) boost

theorem size : 82 ≤ quota := by
  have := Trio.reserve
  have := Trio.roundSize
  omega

theorem enough : NestedRun.turns - 5 ≤ turns := by
  have := Trio.reserve
  unfold turns
  omega

private theorem times {x : Nat} (lo : 12 ≤ x) : 64*x ≤ weak x := by
  apply le_trans _ (Spine.weakExp _ (by omega))
  induction x,lo using Nat.le_induction with
  | base => decide
  | succ x _ ih => rw [Nat.pow_succ]; omega

theorem extraLarge : 844424930131964 + NestedRun.length ≤ extra := by
  have low := size
  have small : weak quota ≤ extra := SafeGrowth.iterSteps weakGrow (by omega : 1 ≤ quota)
  have a := (Nat.pow_le_pow_right (by decide : 0 < 2) low).trans
    ((Spine.weakExp _ (by omega)).trans small)
  have b := (times (by omega : 12 ≤ quota)).trans small
  have c : NestedRun.length / 3 = quota := rfl
  omega

theorem initialWidth : width ≤ iterate weak 3 extra := by
  have e := extraLarge
  have a : 64*extra ≤ weak extra := times (by omega)
  have b : single ≤ weak (weak extra) :=
    FundingTail.peakMono _ (Nat.add_le_add_right (by omega :
      844424930131964 + NestedRun.length + extra ≤ weak extra) 1)
  have c := weakGrow (weak extra)
  have d := times (by omega : 12 ≤ weak (weak extra))
  change width ≤ weak (weak (weak extra))
  unfold width
  omega

theorem oldWidth : width ≤ bank := SafeGrowth.iterSteps weakGrow (Nat.zero_le turns)

private theorem trade {q t : Nat} (h : 82 ≤ q) (pay : 3*q+3 ≤ t) :
    iterate weak ((q+3)+(q/4-5)+1) q ≤ middle t := by
  have a := Spine.four (q/2) (by omega)
  have fit : q/2+3+2*(q+q/4) ≤ t := by omega
  have move := Trio.middleLower (n:=q+q/4) (x:=q/2) (by omega) fit
  rw [show q+q/4=1+((q+3)+(q/4-5)+1) by omega,SafeGrowth.plus] at move
  exact (TwinRun.iterateMono le_rfl (by omega : q ≤ weak (q/2))).trans move

theorem rows : weak bank ≤ middle (initial+thick initial) := by
  have price : 3*quota+3 ≤ initial+thick initial := by
    have := Trio.thickLower
    have : 3 ≤ initial := by decide
    unfold quota
    omega
  have bound := trade size price
  rw [SafeGrowth.last,SafeGrowth.plus,SafeGrowth.plus] at bound
  have fit : width ≤ iterate weak 3 (iterate weak quota quota) := initialWidth
  exact (FundingTail.peakMono _ (Nat.add_le_add_right
    (TwinRun.iterateMono (a:=turns) le_rfl fit) 1)).trans bound

theorem reserve : 64*bank ≤ wide := by
  have h : 12 ≤ bank := (by unfold width; omega : 12 ≤ width).trans oldWidth
  exact ((times h).trans rows).trans (by unfold wide Trio.duration; omega)

theorem budget : 21 + PureFinal.width + 4*(NestedRun.steps+1+extra+bonus+4*bank) ≤ start := by
  have slots : 4*PureFinal.width ≤ NestedRun.length :=
    TwinRun.lengthLarge.trans (NestedRun.previous.trans
      (NestedRun.raise (by have := NestedRun.ample; omega : 2 ≤ NestedRun.count)))
  have bound := oldWidth
  have := reserve
  unfold width at bound
  unfold start bonus NestedRun.steps
  omega

theorem capacity : extend + 1 ≤ clock := by
  have h := PhaseBudget.capacity budget
  rw [SafeGrowth.plus,SafeGrowth.plus,SafeGrowth.plus] at h
  exact h

private theorem raise {x : Nat} (lo : 30 ≤ x) (k : Nat) : x+k ≤ iterate jump k x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [SafeGrowth.last]
    have a := Repeated.advance (x:=iterate jump k x) (by omega) (by omega) le_rfl
    unfold Repeated.climb at a
    omega

theorem longer : boost + 4*bank < clock :=
  (raise (PhaseBudget.prior.trans PhaseBudget.old) (4*bank)).trans_lt capacity

theorem localGain : iterate Repeated.climb (4*bank) boost < extend := by
  have a := PhaseBudget.prior.trans PhaseBudget.old
  have p : 1 ≤ 4*bank := by have h := oldWidth; unfold width at h; omega
  have h := Repeated.follow (by omega : 0 < boost) a le_rfl (Nat.le_refl (4*bank-1))
  rwa [Nat.sub_add_cancel p] at h

theorem comparison :
    iterate Repeated.climb (4*bank) boost < extend ∧ finish extend < FriedmanOrderBridge.TREE 3 := by
  rw [PhaseBudget.formula]
  exact ⟨localGain, PhaseBudget.rise capacity⟩

#print axioms rows
#print axioms reserve
#print axioms capacity
#print axioms longer
#print axioms comparison
end TreeThree.ExtraWidth
