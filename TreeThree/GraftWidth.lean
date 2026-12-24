import TreeThree.GraftRows

/-! The first two diagonal jumps already cover the old reserve. The
remaining jumps transfer from that reserve to the new one. -/
noncomputable section
namespace TreeThree.GraftWidth
open PhaseBudget (width clock start bonus)
open Trio (initial middle thick wide extra)
open TrioMore (triple)
open MarkerGrowth (iterate)
open GraftRows (jump rounds length)
open GuardTriple (gain)
open GuardWidth (rows times middleFunds)
open GoucherRuns (weak weakGrow)
open PrefixWidth (more mono pairSteps)

theorem compare {a b x y : Nat} (n : a ≤ b) (h : x ≤ y) :
    iterate gain a x ≤ iterate gain b y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le n
  rw [SafeGrowth.plus]
  exact more k (SafeGrowth.iterMono mono _ h)

theorem jumpMono {x y : Nat} (h : x ≤ y) : jump x ≤ jump y :=
  compare h h

theorem old : 82 ≤ PrefixWidth.bank :=
  PrefixWidth.large.trans PrefixWidth.budgetGain.le

theorem earlier : PrefixWidth.bank ≤ iterate gain 5 GuardPrefix.length := by
  have a := pairSteps PrefixWidth.large
  have b := (pairSteps (PrefixWidth.large.trans PrefixWidth.firstBig)).trans
    (SafeGrowth.iterMono mono 2 a)
  rw [←SafeGrowth.plus] at b
  rw [show 5=2+2+1 by decide,SafeGrowth.last]
  have c : 11 ≤ PrefixWidth.second :=
    (show 11 ≤ 82 by decide).trans (PrefixWidth.large.trans
      (PrefixWidth.firstBig.trans PrefixWidth.secondBig))
  exact (GuardWidth.ample c).trans (mono b)

theorem firstJump : weak GuardPrefix.index + 5 ≤ jump 10 := by
  have u : weak 10 ≤ gain 10 :=
    SafeGrowth.iterSteps weakGrow (by have := weakGrow 10; omega : 1 ≤ weak 10-1)
  have q : GuardPrefix.index + 5 ≤ gain 10 := by
    have v : weak 3 ≤ weak 10 := Spine.mono 0 (by decide : 3 ≤ 10)
    rw [WeakExact.value] at v
    unfold GuardPrefix.index
    omega
  have r : weak GuardPrefix.index + 5 ≤ weak (GuardPrefix.index+5) := by
    have steps (n : Nat) : weak GuardPrefix.index + n ≤ weak (GuardPrefix.index+n) := by
      induction n with
      | zero => exact le_rfl
      | succ n ih => exact (Nat.add_le_add_right ih 1).trans (GuardPrefix.weakStep _)
    exact steps 5
  have mg : weak (GuardPrefix.index+5) ≤ weak (gain 10) := Spine.mono 0 q
  exact more 8 ((r.trans mg).trans (GuardWidth.ample (GuardTriple.ample le_rfl)))

theorem secondJump : PrefixWidth.bank ≤ iterate jump 2 10 := by
  apply earlier.trans
  rw [GuardPrefix.length,←SafeGrowth.plus]
  have h : GuardPrefix.input ≤ jump 10 :=
    le_trans (weakGrow GuardPrefix.index) (le_trans (Nat.le_add_right _ _) firstJump)
  exact compare firstJump h

theorem ahead : iterate jump (rounds-2) PrefixWidth.bank ≤ iterate jump rounds 10 := by
  have h : 2 ≤ rounds := by unfold rounds; have := PrefixWidth.count; omega
  apply (SafeGrowth.iterMono jumpMono (rounds-2) secondJump).trans
  rw [←SafeGrowth.plus,Nat.add_sub_of_le h]

theorem floor : PrefixWidth.bank ≤ iterate jump rounds 10 := by
  have q (n x : Nat) : x ≤ iterate jump n x := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [SafeGrowth.last]; exact more _ ih
  exact (q _ _).trans ahead

theorem larger : 64*PrefixWidth.bank ≤ length := by
  have lo : 12 ≤ PrefixWidth.bank := (show 12 ≤ 82 by decide).trans old
  have a := (times lo).trans (GuardWidth.ample (by omega))
  have pos : 1 ≤ weak GuardPrefix.index := by have := weakGrow GuardPrefix.index; omega
  exact a.trans (compare pos floor)

def first := rows length
def second := rows first
def bank := weak second

theorem large : 82 ≤ length := by have := larger; have := old; omega
theorem firstBig : length ≤ first := SafeGrowth.iterSteps weakGrow (Nat.zero_le _)
theorem secondBig : first ≤ second := SafeGrowth.iterSteps weakGrow (Nat.zero_le _)
theorem budgetGain : length < bank :=
  (firstBig.trans secondBig).trans_lt (weakGrow second)
theorem rich : 64*PrefixWidth.bank ≤ bank := larger.trans budgetGain.le
theorem surplus : iterate jump (rounds-2) PrefixWidth.bank < bank :=
  (more _ ahead).trans_lt budgetGain

theorem firstStage : 4*first+6 ≤ thick initial := by
  have p := GraftRows.actual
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

def extend := iterate WidthBoost.jump (4*bank) PrefixWidth.extend

theorem budget :
    21 + PureFinal.width +
    4*(NestedRun.steps+1+extra+bonus+4*ExtraWidth.bank+4*GuardWidth.bank+
      4*PrefixWidth.bank+4*bank) ≤ start := by
  have slots : 4*PureFinal.width ≤ NestedRun.length :=
    TwinRun.lengthLarge.trans (NestedRun.previous.trans
      (NestedRun.raise (by have := NestedRun.ample; omega : 2 ≤ NestedRun.count)))
  have bound := ExtraWidth.oldWidth
  have := GuardWidth.rich
  have := PrefixWidth.rich
  have := reserve
  have := rich
  unfold width at bound
  unfold start bonus NestedRun.steps
  omega

theorem capacity : extend + 1 ≤ clock := by
  have h := PhaseBudget.capacity budget
  rw [SafeGrowth.plus,SafeGrowth.plus,SafeGrowth.plus,SafeGrowth.plus,SafeGrowth.plus,
    SafeGrowth.plus] at h
  exact h

theorem previous : 30 ≤ GuardWidth.extend :=
  PrefixWidth.previous.trans (Repeated.jumps PrefixWidth.previous _)

theorem localGap : PrefixWidth.extend + 4*bank ≤ extend :=
  PrefixWidth.raise (previous.trans (Repeated.jumps previous _)) _

#print axioms firstJump
#print axioms secondJump
#print axioms surplus
#print axioms reserve
#print axioms capacity
#print axioms localGap
end TreeThree.GraftWidth
end
