import TreeThree.NestPlay

/-! A nested phase covers the previous reserve. The margin left by
the full run can be spent on further endgame iterations. -/
noncomputable section
namespace TreeThree.NestWidth
open PhaseBudget (width clock start bonus)
open Trio (initial middle thick wide extra)
open TrioMore (triple)
open MarkerGrowth (iterate)
open VectorGrowth (diag seed diagGrow advance seedTags)
open NestGrowth (phi rise)
open NestRun (phases length)
open GuardTriple (gain)
open GuardWidth (rows times middleFunds)
open GoucherRuns (weak weakGrow)
open PrefixWidth (more mono pairSteps)

theorem old : 82 ≤ VectorWidth.bank :=
  VectorWidth.large.trans VectorWidth.budgetGain.le

theorem earlier : VectorWidth.bank ≤ iterate gain 5 VectorGrowth.length := by
  have a := pairSteps VectorWidth.large
  have b := (pairSteps (VectorWidth.large.trans VectorWidth.firstBig)).trans
    (SafeGrowth.iterMono mono 2 a)
  rw [←SafeGrowth.plus] at b
  rw [show 5=2+2+1 by decide,SafeGrowth.last]
  have c : 11 ≤ VectorWidth.second :=
    (show 11 ≤ 82 by decide).trans (VectorWidth.large.trans
      (VectorWidth.firstBig.trans VectorWidth.secondBig))
  exact (GuardWidth.ample c).trans (mono b)

/-- One diagonal call from the previous output covers its entire reserve
once the original final rows and five growth steps have been paid for. -/
theorem previousBank :
    VectorWidth.bank ≤ diag (iterate diag VectorGrowth.phases seed) := by
  apply earlier.trans
  rw [VectorGrowth.length,←SafeGrowth.plus]
  have cap := seedTags.trans (advance diagGrow VectorGrowth.phases seed)
  have lo := VectorGrowth.seedLarge.trans (advance diagGrow VectorGrowth.phases seed)
  apply le_trans _ (VectorGrowth.depth (show 1 ≤ iterate diag VectorGrowth.phases seed by omega)
    (by omega : 1 ≤ iterate diag VectorGrowth.phases seed))
  rw [VectorGrowth.level]
  exact GraftWidth.compare cap le_rfl

theorem firstPhase : VectorWidth.bank ≤ phi seed := by
  apply previousBank.trans
  rw [← SafeGrowth.last diag]
  have count : VectorGrowth.phases + 1 ≤ seed := by
    have low : VectorGrowth.phases+1 ≤ GuardPrefix.index := by decide
    exact low.trans ((weakGrow _).le.trans ((Nat.le_add_right _ 5).trans seedTags))
  apply le_trans _ (NestGrowth.covers (show 2 ≤ seed from
    (by decide : 2 ≤ 32).trans NestRun.seedBig))
  have extra {a b x : Nat} (e : a ≤ b) : iterate diag a x ≤ iterate diag b x := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le e
    rw [SafeGrowth.plus]
    exact advance diagGrow _ _
  exact extra count

theorem ahead : iterate phi (phases-1) VectorWidth.bank ≤ iterate phi phases seed := by
  have h : 1 ≤ phases := by decide
  apply (SafeGrowth.iterMono NestGrowth.mono (phases-1) firstPhase).trans
  change iterate phi (phases-1) (iterate phi 1 seed) ≤ _
  rw [← SafeGrowth.plus, Nat.add_sub_of_le h]

theorem floor : VectorWidth.bank ≤ iterate phi phases seed :=
  (advance rise _ _).trans ahead

theorem larger : 64*VectorWidth.bank ≤ length := by
  have lo : 12 ≤ VectorWidth.bank := (show 12 ≤ 82 by decide).trans old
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
theorem rich : 64*VectorWidth.bank ≤ bank := larger.trans budgetGain.le
theorem surplus : iterate phi (phases-1) VectorWidth.bank < bank :=
  (more (weak GuardPrefix.index) ahead).trans_lt budgetGain

theorem firstStage : 4*first+6 ≤ thick initial := by
  have p := NestRun.actual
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

def extend := iterate WidthBoost.jump (4*bank) VectorWidth.extend

theorem budget :
    21 + PureFinal.width +
    4*(NestedRun.steps+1+extra+bonus+4*ExtraWidth.bank+4*GuardWidth.bank+
      4*PrefixWidth.bank+4*GraftWidth.bank+4*VectorWidth.bank+4*bank) ≤ start := by
  have slots : 4*PureFinal.width ≤ NestedRun.length :=
    TwinRun.lengthLarge.trans (NestedRun.previous.trans
      (NestedRun.raise (by have := NestedRun.ample; omega : 2 ≤ NestedRun.count)))
  have bound := ExtraWidth.oldWidth
  have := GuardWidth.rich
  have := PrefixWidth.rich
  have := GraftWidth.rich
  have := VectorWidth.rich
  have := reserve
  have := rich
  unfold width at bound
  unfold start bonus NestedRun.steps
  omega

theorem capacity : extend + 1 ≤ clock := by
  have h := PhaseBudget.capacity budget
  rw [SafeGrowth.plus,SafeGrowth.plus,SafeGrowth.plus,SafeGrowth.plus,SafeGrowth.plus,
    SafeGrowth.plus,SafeGrowth.plus,SafeGrowth.plus] at h
  exact h

theorem previous : 30 ≤ GraftWidth.extend :=
  VectorWidth.previous.trans (Repeated.jumps VectorWidth.previous _)

theorem localGap : VectorWidth.extend + 4*bank ≤ extend :=
  PrefixWidth.raise (previous.trans (Repeated.jumps previous _)) _

#print axioms old
#print axioms earlier
#print axioms previousBank
#print axioms firstPhase
#print axioms ahead
#print axioms floor
#print axioms larger
#print axioms large
#print axioms firstBig
#print axioms secondBig
#print axioms budgetGain
#print axioms rich
#print axioms surplus
#print axioms firstStage
#print axioms reserve
#print axioms budget
#print axioms capacity
#print axioms previous
#print axioms localGap
end TreeThree.NestWidth
end
