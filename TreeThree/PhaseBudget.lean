import TreeThree.TrioInterval

/-! A lower bound on when the last two open games can begin. We retain
the two-side turns separately from their final effect on TREE(3). -/
namespace TreeThree.PhaseBudget
open TreeResearch GlobalExchange FundingShapes NativeBranches
open MarkerGrowth (iterate)
open GoucherRuns (weak)
open WidthBoost (jump Series line)
open MarkedNext (Double)
open UpperGhost (P Y order)
open DPrelude (green)
open Trio (wide extra)
open SharedFinish (run)
open FriedmanOrderBridge (TREE)

abbrev family := Double P Y (green 2)
noncomputable def start := 10 + wide
noncomputable def clock := 5 + (wide + peak start family)
noncomputable def finish (b : ℕ) := run (run b + 7) - 1

theorem formula : TREE 3 = finish clock := Trio.formula order

theorem rise : StrictMono finish := by
  intro x y h
  have a := SharedFinish.strict (Nat.add_lt_add_right (SharedFinish.strict h) 7)
  have b : 7 ≤ run (run x + 7) := by
    unfold run SharedFinish.pureEnd SharedFinish.next
    omega
  unfold finish
  omega

theorem shift {x : ℕ} (h : 30 ≤ x) : Repeated.climb x < finish x := by
  have lo : 8 ≤ x := by omega
  have a := WidthBoost.loaded h
  rw [SharedFinish.openRun lo] at a
  have hi : 8 ≤ run x := by
    have b := SharedFinish.openRun lo
    omega
  rw [SharedFinish.openRun hi] at a
  have m := SharedFinish.strict (show run x < run x + 7 by omega)
  exact (WidthBoost.gap h).trans_le (by unfold finish; omega)

/-- All rows of the earlier local construction are valid two-side moves. -/
theorem doubleRow {d : ℕ} {X : Bi}
    (h : Series P Y (green 2) 1 d X) : family (real X) := by
  obtain ⟨j, _, allowed, width, Z, rfl⟩ := h
  refine ⟨⟨allowed, ?_⟩, ?_⟩
  · intro miss
    have clear : ∀ i : Fin (1+1), 1 ≤ i.val →
        ¬ EJ.Has (T5.arms (WidthBoost.pad 1 j Z) (fun _ : Fin 1 => line j) i) := by
      intro i le
      cases i using Fin.cases with
      | zero => simp at le
      | succ i => exact WidthBoost.clearLine _
    obtain ⟨a,hit⟩ := MarkedNext.two (by decide : 2 ≤ 1+1) clear (green 2)
    exact miss a ((NativeBranches.exact ..).mp hit)
  · intro e
    have three : WidthBoost.Width (green 2) 3 (MarkedNext.three (green 2)) :=
      ⟨Greens.gs 3,EightGreen.noTag (fun _ => Eight.green),rfl⟩
    exact (by decide : ¬ 3 ≤ 1+1)
      (WidthBoost.widthOrder order.payload three width ((NativeBranches.exact ..).mpr e))

theorem capacity {k : ℕ} (fee : 21+PureFinal.width+4*k ≤ start) :
    iterate jump k PureFinal.lower + 1 ≤ clock := by
  obtain ⟨n,⟨xs,ok,len,each⟩,enough⟩ := TwinRun.budget order fee
  have play : TreeLegal start (xs.map real) :=
    transfer real (fun e => (NativeBranches.exact ..).mpr e) (fun _ => Nat.le_refl _) ok
  have cap := (peakSpec start family).2 _ play (by
    intro T h
    obtain ⟨X,m,rfl⟩ := List.mem_map.mp h
    exact doubleRow (each X m))
  rw [List.length_map] at cap
  have q : start = 10 + wide := rfl
  unfold clock
  omega

/-- Explicit lengths without a restricted triple maximum. -/
noncomputable def single := weak (844424930131964 + NestedRun.length + extra)
noncomputable def width := 844424930131962 + NestedRun.length + extra + single
noncomputable def bonus := single / 8
noncomputable def boost := iterate jump bonus Trio.lower
def cycles (x : ℕ) := 2^(x - 3)
def arithmetic := iterate Repeated.climb (cycles Trio.rounds) Trio.fixedLow

theorem singleFits : single ≤ weak (Trio.next Trio.initial-3) := by
  apply FundingTail.peakMono
  have := Trio.thickLower
  have := Trio.pairLower
  unfold Trio.next
  have : Trio.initial = 844424930131967 := rfl
  omega

theorem wideFits : width ≤ wide := by
  have := Trio.thickLower
  have := Trio.pairLower
  have := singleFits
  unfold width wide Trio.duration
  omega

theorem above : weak extra ≤ single :=
  FundingTail.peakMono _ (Nat.add_le_add_right (Nat.le_add_left _ _) _)

theorem times : 16*extra ≤ single := by
  have aux (x : ℕ) (h : 8 ≤ x) : 16*x ≤ 2^x := by
    induction x, h using Nat.le_induction with
    | base => decide
    | succ x _ ih => rw [Nat.pow_succ]; omega
  have a := Trio.roundsBig.trans Trio.roundFits
  exact (aux extra (by omega)).trans ((Spine.weakExp extra (by omega)).trans above)

theorem ample : 30 ≤ bonus := by
  have a := times
  have b := Trio.roundsBig.trans Trio.roundFits
  unfold bonus
  omega

theorem budget : 21 + PureFinal.width + 4*(NestedRun.steps+1+extra+bonus) ≤ start := by
  have slots : 4*PureFinal.width ≤ NestedRun.length :=
    TwinRun.lengthLarge.trans (NestedRun.previous.trans
      (NestedRun.raise (by have := NestedRun.ample; omega : 2 ≤ NestedRun.count)))
  apply Nat.le_trans _ (Nat.add_le_add_left wideFits 10)
  have pay := times
  unfold width NestedRun.steps bonus
  omega

theorem prior : 30 ≤ Trio.lower := TwinRun.oldLarge.trans Trio.strict.le

theorem route : boost + 1 ≤ clock := by
  unfold boost Trio.lower NestedRun.lower
  rw [← SafeGrowth.plus, ← SafeGrowth.plus, ← Nat.add_assoc (NestedRun.steps+1) extra bonus]
  exact capacity budget

theorem old : Trio.lower ≤ boost := Repeated.jumps prior bonus

private theorem split {n m s : ℕ} (lo : 20 ≤ n) (hi : n ≤ m) (h : 2^m ≤ s) :
    cycles n ≤ s/8 := by
  unfold cycles
  have a := Nat.pow_le_pow_right (by decide : 0 < 2) hi
  rw [Nat.le_div_iff_mul_le (by decide)]
  calc
    _ = 2^(n-3+3) := (Nat.pow_add 2 (n-3) 3).symm
    _ ≤ _ := by rw [Nat.sub_add_cancel (by omega)]; exact a.trans h

theorem paid : cycles Trio.rounds ≤ single / 8 :=
  split (s:=single) Trio.roundsBig Trio.roundFits
    ((Spine.weakExp extra (by have := Trio.roundFits; have := Trio.roundsBig; omega)).trans above)

theorem improvement {x : ℕ} (pos : 0 < x) (le : x ≤ Trio.lower) :
    iterate Repeated.climb bonus x < boost := by
  have h := Repeated.follow pos prior le (Nat.le_refl (bonus-1))
  rwa [Nat.sub_add_cancel (by have := ample; omega : 1 ≤ bonus)] at h

theorem localGain : iterate Repeated.climb bonus Trio.lower < boost :=
  improvement (by have := prior; omega) le_rfl

theorem fixedPos : 0 < Trio.fixedLow :=
  lt_of_le_of_lt (Nat.zero_le _) Trio.arithmetic.1

theorem posCycles (n : ℕ) : 1 ≤ cycles n := Nat.two_pow_pos _

theorem fixed : arithmetic < boost := by
  have pos := posCycles Trio.rounds
  have fits : cycles Trio.rounds ≤ bonus := paid
  have h := Repeated.follow fixedPos prior Trio.fixed.le (Nat.sub_le_sub_right fits 1)
  rwa [Nat.sub_add_cancel pos,Nat.sub_add_cancel (by have := ample; omega : 1 ≤ bonus)] at h

theorem localBound : finish boost < TREE 3 := by
  rw [formula]
  exact rise route

theorem comparison :
    iterate Repeated.climb bonus Trio.lower < boost ∧
    Repeated.climb boost < finish boost ∧ finish boost < TREE 3 :=
  ⟨localGain, shift (prior.trans old), localBound⟩

#print axioms comparison
#print axioms capacity
#print axioms route
#print axioms paid
#print axioms fixed

end TreeThree.PhaseBudget
