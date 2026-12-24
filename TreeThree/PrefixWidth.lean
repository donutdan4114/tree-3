import TreeThree.GuardPrefix
import TreeThree.ScoreRun

/-! Carry the preliminary play through both Pair stages. The resulting
reserve exceeds seven iterations of GuardTriple.gain on the old reserve. -/
noncomputable section
namespace TreeThree.PrefixWidth
open PhaseBudget (width boost clock start bonus finish)
open Trio (initial middle thick wide extra)
open TrioMore (triple)
open MarkerGrowth (iterate)
open GuardPrefix (length)
open GuardTriple (gain)
open GuardWidth (rows times middleFunds)
open GoucherRuns (weak weakGrow)
open WidthBoost (jump)
open Bracket (score last)

theorem count : NestedRun.count + 12 ≤ weak GuardPrefix.index := by
  have grow (x n : Nat) : weak x + n ≤ weak (x+n) := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (Nat.add_le_add_right ih 1).trans (GuardPrefix.weakStep _)
  exact grow 281474976710640 12

theorem mono {x y : Nat} (h : x ≤ y) : gain x ≤ gain y :=
  TwinRun.iterateMono (Nat.sub_le_sub_right (Spine.mono 0 h) 1) h

theorem grow (x : Nat) : x ≤ gain x :=
  SafeGrowth.iterSteps weakGrow (Nat.zero_le _)

theorem more (n : Nat) {x y : Nat} (h : x ≤ y) : x ≤ iterate gain n y := by
  induction n with
  | zero => exact h
  | succ n ih => rw [SafeGrowth.last]; exact ih.trans (grow _)

theorem ahead : iterate gain 12 GuardTriple.length ≤ length := by
  rw [GuardTriple.length,←SafeGrowth.plus]
  obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le count
  unfold length
  rw [h,SafeGrowth.plus gain (NestedRun.count+12)]
  exact more _ (SafeGrowth.iterMono mono _ (by decide : 11 ≤ GuardPrefix.input))

theorem pairSteps {x : Nat} (h : 82 ≤ x) : rows x ≤ iterate gain 2 x := by
  have a := weakGrow x
  have b := grow x
  have e : rows x = weak (gain x) := by
    unfold rows gain
    rw [←SafeGrowth.last weak (weak x-1) x,Nat.sub_add_cancel (by omega : 1 ≤ weak x)]
  rw [e]
  exact GuardWidth.ample (by omega : 11 ≤ gain x)

theorem earlier : GuardWidth.bank ≤ iterate gain 5 GuardTriple.length := by
  have a := pairSteps GuardWidth.large
  have b := (pairSteps GuardWidth.firstBig).trans (SafeGrowth.iterMono mono 2 a)
  rw [←SafeGrowth.plus] at b
  rw [show 5=2+2+1 by decide,SafeGrowth.last]
  have c : 11 ≤ GuardWidth.second := by
    have := GuardWidth.secondBig
    have := GuardWidth.firstBig
    omega
  exact (GuardWidth.ample c).trans (mono b)

theorem steps : iterate gain 7 GuardWidth.bank ≤ length := by
  refine (SafeGrowth.iterMono mono 7 earlier).trans ?_
  rw [←SafeGrowth.plus]
  exact ahead

theorem old : 82 ≤ GuardWidth.bank := by
  have := GuardWidth.secondBig
  have := GuardWidth.firstBig
  have := weakGrow GuardWidth.second
  unfold GuardWidth.bank
  omega

theorem larger : 64*GuardWidth.bank ≤ length := by
  have a := (times (by have := old; omega : 12 ≤ GuardWidth.bank)).trans
    (GuardWidth.ample (by have := old; omega))
  exact (more 6 a).trans steps

def first := rows length
def second := rows first
def bank := weak second

theorem large : 82 ≤ length := by have := larger; have := old; omega
theorem firstBig : length ≤ first := SafeGrowth.iterSteps weakGrow (Nat.zero_le _)
theorem secondBig : first ≤ second := SafeGrowth.iterSteps weakGrow (Nat.zero_le _)
theorem budgetGain : length < bank :=
  (firstBig.trans secondBig).trans_lt (weakGrow second)
theorem rich : 64*GuardWidth.bank ≤ bank := larger.trans budgetGain.le
theorem surplus : iterate gain 7 GuardWidth.bank < bank := steps.trans_lt budgetGain

theorem firstStage : 4*first+6 ≤ thick initial := by
  have p := GuardPrefix.actual
  have h : 27 ≤ initial := by decide
  have a := middleFunds large (t:=initial+triple initial-1) (by omega)
  rw [TrioMore.thickLength (by omega)]
  exact a.2.trans (Nat.le_add_left _ _)

theorem reserve : 64*bank ≤ wide := by
  have h : 27 ≤ initial := by decide
  have a := firstStage
  have p := (middleFunds (large.trans firstBig) (t:=initial+thick initial) (by omega)).1
  change bank ≤ middle (initial+thick initial) at p
  have m : weak bank ≤ weak (Trio.next initial-3) :=
    FundingTail.peakMono _ (Nat.add_le_add_right (by unfold Trio.next; omega) 1)
  have b : 12 ≤ bank := by have := budgetGain; have := large; omega
  exact ((times b).trans m).trans (by unfold wide Trio.duration; omega)

def extend := iterate jump (4*bank) GuardWidth.extend

theorem budget :
    21 + PureFinal.width +
    4*(NestedRun.steps+1+extra+bonus+4*ExtraWidth.bank+4*GuardWidth.bank+4*bank) ≤ start := by
  have slots : 4*PureFinal.width ≤ NestedRun.length :=
    TwinRun.lengthLarge.trans (NestedRun.previous.trans
      (NestedRun.raise (by have := NestedRun.ample; omega : 2 ≤ NestedRun.count)))
  have bound := ExtraWidth.oldWidth
  have := GuardWidth.rich
  have := reserve
  have := rich
  unfold width at bound
  unfold start bonus NestedRun.steps
  omega

theorem capacity : extend + 1 ≤ clock := by
  have h := PhaseBudget.capacity budget
  rw [SafeGrowth.plus,SafeGrowth.plus,SafeGrowth.plus,SafeGrowth.plus,SafeGrowth.plus] at h
  exact h

theorem raise {x : Nat} (lo : 30 ≤ x) (k : Nat) : x+k ≤ iterate jump k x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [SafeGrowth.last]
    have a := Repeated.advance (x:=iterate jump k x) (by omega) (by omega) le_rfl
    unfold Repeated.climb at a
    omega

theorem previous : 30 ≤ ExtraWidth.extend :=
  PhaseBudget.prior.trans (PhaseBudget.old.trans
    (Repeated.jumps (PhaseBudget.prior.trans PhaseBudget.old) _))

theorem localGap : GuardWidth.extend + 4*bank ≤ extend :=
  raise (previous.trans (Repeated.jumps previous _)) _

theorem scoreGap :
    iterate score bank (score (last (finish GuardWidth.extend)+1)) ≤ finish extend ∧
      finish extend < FriedmanOrderBridge.TREE 3 := by
  constructor
  · exact (ScoreRun.rounded (previous.trans (Repeated.jumps previous _))
      (by have := rich; have := old; omega)).trans (PhaseBudget.rise.monotone localGap)
  rw [PhaseBudget.formula]
  exact PhaseBudget.rise capacity

#print axioms count
#print axioms ahead
#print axioms steps
#print axioms surplus
#print axioms reserve
#print axioms capacity
#print axioms scoreGap
end TreeThree.PrefixWidth
end
