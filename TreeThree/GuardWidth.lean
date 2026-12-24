import TreeThree.GuardTriplePlay

/-! A guarded three-arm play, two guarded two-arm plays and the
remaining one-colour games fund additional jumps at width two. -/
noncomputable section
namespace TreeThree.GuardWidth
open TreeResearch GlobalExchange
open PhaseBudget (width boost clock start single bonus finish)
open Trio (initial middle thick wide quota extra)
open TrioMore (pair triple)
open GuardTriple (gain length)
open MarkerGrowth (iterate)
open GoucherRuns (weak weakGrow)
open WidthBoost (jump)

def rows (x : Nat) := iterate weak (weak x) x
def first := rows length
def second := rows first
def bank := weak second

theorem ample {x : Nat} (h : 11 ≤ x) : weak x ≤ gain x :=
  SafeGrowth.iterSteps weakGrow (by have := weakGrow x; omega : 1 ≤ weak x - 1)

theorem bigger {x : Nat} (h : 11 ≤ x) : NestedRun.gain x < gain x := by
  have := Spine.four x h
  have a := TwinRun.iterateMono (x:=x) (y:=x) (show x+1 ≤ weak x-1 by omega) le_rfl
  rw [SafeGrowth.last] at a
  exact (weakGrow _).trans_le a

theorem ahead : NestedRun.gain 12 < gain 11 := by
  have a := TwinRun.iterateMono (x:=12) (y:=weak 11) (a:=13) (b:=weak 11 - 2)
    (by have := Spine.four 11 le_rfl; omega) (weakGrow 11)
  rw [SafeGrowth.last] at a
  unfold gain
  rw [show weak 11-1=(weak 11-2)+1 by have := weakGrow 11; omega,iterate]
  exact (weakGrow _).trans_le a

theorem strict (i : Nat) : iterate NestedRun.gain (i+1) 12 < iterate gain (i+1) 11 := by
  induction i with
  | zero => exact ahead
  | succ n ih =>
    have big : 12 ≤ iterate NestedRun.gain (n+1) 12 := NestedRun.raise (Nat.zero_le _)
    rw [SafeGrowth.last,SafeGrowth.last gain]
    exact (NestedRun.mono ih.le).trans_lt (bigger (by omega))

theorem longer : NestedRun.length < length := by
  have p := NestedRun.ample
  have a := strict (NestedRun.count-1)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ NestedRun.count)] at a

theorem large : 82 ≤ length := by
  have h := ExtraWidth.size
  unfold Trio.quota at h
  have := longer
  omega

theorem times {x : Nat} (lo : 12 ≤ x) : 64*x ≤ weak x := by
  apply le_trans _ (Spine.weakExp _ (by omega))
  induction x,lo using Nat.le_induction with
  | base => decide
  | succ x _ ih => rw [Nat.pow_succ]; omega

theorem previous : ExtraWidth.bank ≤ first := by
  have f := ExtraWidth.initialWidth
  have a : quota ≤ length := by unfold quota; have := longer; omega
  have b := Spine.four length (by have := large; omega)
  have k : quota + 3 + ExtraWidth.turns ≤ weak length - 1 := by
    unfold ExtraWidth.turns
    omega
  unfold ExtraWidth.bank
  apply (TwinRun.iterateMono le_rfl f).trans
  unfold extra NestedRun.gain
  rw [←SafeGrowth.plus,←SafeGrowth.plus]
  exact TwinRun.iterateMono (by omega : quota + (3 + ExtraWidth.turns) ≤ weak length) a

theorem firstBig : 82 ≤ first := by
  exact large.trans (SafeGrowth.iterSteps weakGrow (Nat.zero_le _))

theorem secondBig : 64*first ≤ second :=
  (times (by have := firstBig; omega)).trans
    (SafeGrowth.iterSteps weakGrow (by have := weakGrow first; omega : 1 ≤ weak first))

theorem rich : 64*ExtraWidth.bank ≤ bank := by
  have a := previous
  have b := secondBig
  have c := weakGrow second
  unfold bank
  omega

theorem middleFunds {x t : Nat} (h : 82 ≤ x) (fit : 3*x+7 ≤ t) :
    weak (rows x) ≤ middle t ∧ 4*rows x+6 ≤ middle t := by
  have low : rows x ≤ pair t := GuardPair.allRows (x:=x) (by omega) (by omega)
  have l : 82 ≤ rows x := h.trans (SafeGrowth.iterSteps weakGrow (Nat.zero_le _))
  have hi : weak (rows x) ≤ weak (t+pair t-4) :=
    FundingTail.peakMono _ (Nat.add_le_add_right (by omega) 1)
  have exactM := TrioMore.middleLength (by omega : 26 ≤ t)
  have huge := times (by omega : 12 ≤ rows x)
  constructor <;> omega

theorem firstStage : 4*first+6 ≤ thick initial := by
  have p := GuardTriple.actual
  have h : 27 ≤ initial := by decide
  have a := middleFunds large (t:=initial+triple initial-1) (by omega)
  rw [TrioMore.thickLength (by omega)]
  exact a.2.trans (Nat.le_add_left _ _)

theorem reserve : 64*bank ≤ wide := by
  have h : 27 ≤ initial := by decide
  have a := firstStage
  have p := (middleFunds firstBig (t:=initial+thick initial) (by omega)).1
  change bank ≤ middle (initial+thick initial) at p
  have m : weak bank ≤ weak (Trio.next initial-3) :=
    FundingTail.peakMono _ (Nat.add_le_add_right (by unfold Trio.next; omega) 1)
  have b : 12 ≤ bank := by
    have := weakGrow second
    have := firstBig
    have := secondBig
    unfold bank
    omega
  exact ((times b).trans m).trans (by unfold wide Trio.duration; omega)

theorem advancement :
    iterate weak (weak ExtraWidth.bank + 1) ExtraWidth.bank ≤ bank := by
  rw [SafeGrowth.last]
  have le : weak ExtraWidth.bank ≤ weak first :=
    FundingTail.peakMono _ (Nat.add_le_add_right previous 1)
  exact FundingTail.peakMono _ (Nat.add_le_add_right (TwinRun.iterateMono le previous) 1)

def extend := iterate jump (4*bank) ExtraWidth.extend

theorem budget :
    21 + PureFinal.width +
    4*(NestedRun.steps+1+extra+bonus+4*ExtraWidth.bank+4*bank) ≤ start := by
  have slots : 4*PureFinal.width ≤ NestedRun.length :=
    TwinRun.lengthLarge.trans (NestedRun.previous.trans
      (NestedRun.raise (by have := NestedRun.ample; omega : 2 ≤ NestedRun.count)))
  have bound := ExtraWidth.oldWidth
  have := reserve
  have := rich
  unfold width at bound
  unfold start bonus NestedRun.steps
  omega

theorem capacity : extend + 1 ≤ clock := by
  have h := PhaseBudget.capacity budget
  rw [SafeGrowth.plus,SafeGrowth.plus,SafeGrowth.plus,SafeGrowth.plus] at h
  exact h

private theorem raise {x : Nat} (lo : 30 ≤ x) (k : Nat) : x+k ≤ iterate jump k x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [SafeGrowth.last]
    have a := Repeated.advance (x:=iterate jump k x) (by omega) (by omega) le_rfl
    unfold Repeated.climb at a
    omega

theorem longerClock : ExtraWidth.extend + 4*bank < clock :=
  (raise (PhaseBudget.prior.trans (PhaseBudget.old.trans
    (Repeated.jumps (PhaseBudget.prior.trans PhaseBudget.old) _))) (4*bank)).trans_lt capacity

#print axioms longer
#print axioms previous
#print axioms rich
#print axioms middleFunds
#print axioms firstStage
#print axioms reserve
#print axioms advancement
#print axioms capacity
#print axioms longerClock
end TreeThree.GuardWidth
end
