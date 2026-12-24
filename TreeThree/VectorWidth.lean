import TreeThree.VectorPlay

/-! A single variable-dimension phase covers the whole earlier reserve.
The remaining phases carry over to the new reserve before rounding. -/
noncomputable section
namespace TreeThree.VectorWidth
open PhaseBudget (width clock start bonus)
open Trio (initial middle thick wide extra)
open TrioMore (triple)
open MarkerGrowth (iterate)
open VectorGrowth (diag seed phases length diagGrow diagMono advance seedTags seedLarge)
open GuardTriple (gain)
open GuardWidth (rows times middleFunds)
open GoucherRuns (weak weakGrow)
open PrefixWidth (more mono pairSteps)

theorem old : 82 ≤ GraftWidth.bank :=
  GraftWidth.large.trans GraftWidth.budgetGain.le

theorem earlier : GraftWidth.bank ≤ iterate gain 5 GraftRows.length := by
  have a := pairSteps GraftWidth.large
  have b := (pairSteps (GraftWidth.large.trans GraftWidth.firstBig)).trans
    (SafeGrowth.iterMono mono 2 a)
  rw [←SafeGrowth.plus] at b
  rw [show 5=2+2+1 by decide,SafeGrowth.last]
  have c : 11 ≤ GraftWidth.second :=
    (show 11 ≤ 82 by decide).trans (GraftWidth.large.trans
      (GraftWidth.firstBig.trans GraftWidth.secondBig))
  exact (GuardWidth.ample c).trans (mono b)

/-- In dimension two the first seed minus one iterations cover all old
countdowns. The last iteration pays for the original rows and five more
gain steps. Higher dimension can only increase this result. -/
theorem firstPhase : GraftWidth.bank ≤ diag seed := by
  have n := seedTags
  have big := seedLarge
  apply earlier.trans
  rw [GraftRows.length,←SafeGrowth.plus]
  apply le_trans _ (VectorGrowth.depth (show 2 ≤ seed by omega) (by omega : 1 ≤ seed))
  rw [VectorGrowth.level,show VectorGrowth.level 1 = GraftRows.jump by rfl]
  conv => rhs; arg 2; rw [← Nat.sub_add_cancel (by omega : 1 ≤ seed)]
  rw [SafeGrowth.last GraftRows.jump]
  have count : GraftRows.rounds ≤ seed - 1 := by unfold GraftRows.rounds; omega
  have a : iterate GraftRows.jump GraftRows.rounds 10 ≤
      iterate GraftRows.jump (seed-1) seed := by
    apply (SafeGrowth.iterMono GraftWidth.jumpMono _ (show 10 ≤ seed by omega)).trans
    obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le count
    rw [h,SafeGrowth.plus]
    exact GraftRows.startLe _ _
  exact GraftWidth.compare (n.trans (GraftRows.startLe (seed-1) seed)) a

theorem ahead : iterate diag (phases-1) GraftWidth.bank ≤ iterate diag phases seed := by
  have h : 1 ≤ phases := by decide
  apply (SafeGrowth.iterMono diagMono (phases-1) firstPhase).trans
  change iterate diag (phases-1) (iterate diag 1 seed) ≤ _
  rw [← SafeGrowth.plus, Nat.add_sub_of_le h]

theorem floor : GraftWidth.bank ≤ iterate diag phases seed :=
  (advance diagGrow _ _).trans ahead

theorem larger : 64*GraftWidth.bank ≤ length := by
  have lo : 12 ≤ GraftWidth.bank := (show 12 ≤ 82 by decide).trans old
  have a := (times lo).trans (GuardWidth.ample (by omega))
  have pos : 1 ≤ weak GuardPrefix.index := by have := weakGrow GuardPrefix.index; omega
  exact a.trans (GraftWidth.compare pos floor)

def first := rows length
def second := rows first
def bank := weak second

theorem large : 82 ≤ length := old.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 64)).trans larger)
private theorem rowsLe (x : Nat) : x ≤ rows x := SafeGrowth.iterSteps weakGrow (Nat.zero_le _)
theorem firstBig : length ≤ first := rowsLe length
theorem secondBig : first ≤ second := rowsLe first
theorem budgetGain : length < bank :=
  (firstBig.trans secondBig).trans_lt (weakGrow second)
theorem rich : 64*GraftWidth.bank ≤ bank := larger.trans budgetGain.le
theorem surplus : iterate diag (phases-1) GraftWidth.bank < bank :=
  (more (weak GuardPrefix.index) ahead).trans_lt budgetGain

theorem firstStage : 4*first+6 ≤ thick initial := by
  have p := VectorPlay.actual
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

def extend := iterate WidthBoost.jump (4*bank) GraftWidth.extend

theorem budget :
    21 + PureFinal.width +
    4*(NestedRun.steps+1+extra+bonus+4*ExtraWidth.bank+4*GuardWidth.bank+
      4*PrefixWidth.bank+4*GraftWidth.bank+4*bank) ≤ start := by
  have slots : 4*PureFinal.width ≤ NestedRun.length :=
    TwinRun.lengthLarge.trans (NestedRun.previous.trans
      (NestedRun.raise (by have := NestedRun.ample; omega : 2 ≤ NestedRun.count)))
  have bound := ExtraWidth.oldWidth
  have := GuardWidth.rich
  have := PrefixWidth.rich
  have := GraftWidth.rich
  have := reserve
  have := rich
  unfold width at bound
  unfold start bonus NestedRun.steps
  omega

theorem capacity : extend + 1 ≤ clock := by
  have h := PhaseBudget.capacity budget
  rw [SafeGrowth.plus,SafeGrowth.plus,SafeGrowth.plus,SafeGrowth.plus,SafeGrowth.plus,
    SafeGrowth.plus,SafeGrowth.plus] at h
  exact h

theorem previous : 30 ≤ PrefixWidth.extend :=
  GraftWidth.previous.trans (Repeated.jumps GraftWidth.previous _)

theorem localGap : GraftWidth.extend + 4*bank ≤ extend :=
  PrefixWidth.raise (previous.trans (Repeated.jumps previous _)) _

#print axioms firstPhase
#print axioms surplus
#print axioms reserve
#print axioms capacity
#print axioms localGap
end TreeThree.VectorWidth
end
