import TreeThree.WidthBoostRoll
import TreeThree.UpperIterFinal
import TreeThree.UpperShiftGap

/-! A comparison with entirely arithmetic iterations, on both sides.
The larger symbolic counts may use one-colour lengths. -/
namespace TreeThree.Repeated
open TreeResearch GlobalExchange
open FriedmanOrderBridge (TREE)
open GoucherRuns (weak weakGrow)
open MarkerGrowth (iterate)
open CapHeight (rounds)
open PureFinal (lower)
open WidthBoost (jump steps)
open UpperShift (pay count)
open PureLevels (R)
open UpperIter (rounded raise cap)

def climb (x : Nat) := x + R (4+x) x
def fixedLow := iterate climb (rounds+1) rounds
def fixedHigh := rounded (4*rounds+20)

theorem initial : 4*rounds ≤ 9 + weak 8 := by
  obtain ⟨xs,ok,_,len⟩ := Layers.blocks 0 (Layers.top (8+1)+1) (8+1)
  have cap := (peakSpec (8+1) (fun _ : Tree 1 => True)).2 _ ok (fun _ _ => trivial)
  rw [List.length_map] at cap
  rw [←CapHeight.eight]
  apply (ClockMath.closeMono (by decide : 8 ≤ 9)).trans
  change 9 + xs.length = Cascade.close 9 at len
  rw [←len]
  exact Nat.add_le_add_left cap 9

theorem large : rounds ≤ lower := by
  have a := initial
  have b := CapHeight.plenty
  have h : weak 8 ≤ PureFinal.count := by
    unfold PureFinal.count PureFinal.width
    omega
  exact (show rounds ≤ PureFinal.count + weak PureFinal.count by omega).trans
    PureFinal.projection.1

theorem enough : rounds ≤ steps := by
  have l : rounds ≤ weak 8 := by have := initial; have := CapHeight.plenty; omega
  have h : weak 8 ≤ iterate weak 4 8 :=
    SafeGrowth.iterSteps weakGrow (by decide : 1 ≤ 4)
  exact l.trans (h.trans WidthBoost.many)

theorem advance {x y} (pos : 0 < x) (h : 30 ≤ y) (le : x ≤ y) :
    climb x < jump y := by
  have d := WidthBoost.depth h
  have l := PureLevels.mono (Nat.add_le_add_left (le.trans d) 4) pos
  have m := WidthBoost.marginAt h le
  unfold climb jump WidthBoost.coreCount
  omega

theorem grew (x k : Nat) : x ≤ iterate climb k x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [SafeGrowth.last]
    exact ih.trans (Nat.le_add_right _ _)

theorem jumps {y} (h : 30 ≤ y) (k : Nat) : y ≤ iterate jump k y := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [SafeGrowth.last]
    exact ih.trans ((Nat.le_add_right _ _).trans (WidthBoost.gap (h.trans ih)).le)

theorem follow {x y} (pos : 0 < x) (h : 30 ≤ y) (le : x ≤ y) {k n : Nat} (paid : k ≤ n) :
    iterate climb (k+1) x < iterate jump (n+1) y := by
  have inj (i : Nat) : iterate climb i x ≤ iterate jump i y := by
    induction i with
    | zero => exact le
    | succ i ih =>
      rw [SafeGrowth.last,SafeGrowth.last jump]
      exact (advance (pos.trans_le (grew x i)) (h.trans (jumps h i)) ih).le
  have rise : iterate jump k y ≤ iterate jump n y := by
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le paid
    rw [SafeGrowth.plus]
    exact jumps (h.trans (jumps h k)) _
  rw [SafeGrowth.last,SafeGrowth.last jump]
  exact advance (pos.trans_le (grew x k)) (h.trans (jumps h n)) ((inj k).trans rise)

theorem bottom : 30 ≤ lower := (show 30 ≤ rounds by have := CapHeight.plenty; omega).trans large

noncomputable def newLow := iterate jump (steps+1) lower
noncomputable def newHigh := rounded count

theorem improve : iterate climb (steps+1) lower < newLow :=
  follow (by have := bottom; omega) bottom le_rfl le_rfl

theorem floor : fixedLow < newLow :=
  follow (by have := CapHeight.plenty; omega) bottom large enough

theorem lowerBound : newLow ≤ TREE 3 := by
  let x := iterate jump steps lower
  have h : 30 ≤ x := bottom.trans (jumps bottom steps)
  have r := UpperGhost.order
  have a := WidthBoost.roll r
  have b := WidthBoost.firstBlock h
  have le : x+WidthBoost.credit x ≤
      10+Twin.marked UpperGhost.P UpperGhost.Y (DPrelude.green 2) 10 :=
    (Nat.add_le_add_left b _).trans a
  have tail := (WidthBoost.secondBlock h).trans (FundingTail.peakMono _ le)
  have g : WidthBoost.coreCount x + 1 ≤
      10+Twin.marked UpperGhost.P UpperGhost.Y (DPrelude.green 2) 10 +
      peak (10+Twin.marked UpperGhost.P UpperGhost.Y (DPrelude.green 2) 10) DGoal.Safe := by
    unfold WidthBoost.coreCount
    omega
  have l := FundingTail.peakMono (fun _ : Tree 1 => True) g
  rw [Twin.formula r,newLow,SafeGrowth.last]
  change WidthBoost.coreCount x + weak (WidthBoost.coreCount x) ≤ _
  unfold PureJump.total weak
  omega

theorem ceiling {k} (pos : 0 < k) (small : k ≤ count) :
    newHigh ≤ rounded k := by
  obtain ⟨hi,lo,ok⟩ := UpperIter.enclosure
  let n := count - k
  have q : n+k = count := Nat.sub_add_cancel small
  have e : iterate raise (n+k) (cap count) ≤ FourLabels.limit := by rwa [q]
  rw [SafeGrowth.plus] at e
  have l := UpperIter.many n (cap count)
  have raw : cap count ≤ cap k :=
    l.trans (UpperIter.recoverMany k (UpperIter.start.trans (hi.trans (lo.trans l))) e).1
  have big := UpperIter.start.trans (UpperIter.budget pos small).1
  exact Bracket.mono ((Bracket.inverse (by omega : 7 ≤ cap k) _).mp (lo.trans raw))

theorem fixedGap :
    newHigh ≤ fixedHigh ∧ iterate raise (4*rounds+19) fixedHigh ≤ UpperGhost.rounded ∧
    iterate CapIter.diagonal (4*rounds+19) fixedHigh < UpperGhost.rounded := by
  have a : 4*rounds+20 ≤ count :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ large) _).trans UpperShift.gap
  obtain ⟨h,l⟩ := UpperIter.budget (by omega) a
  have d := UpperIter.distance h l (by omega)
  rw [show 4*rounds+20-1=4*rounds+19 by omega] at d
  exact ⟨ceiling (by omega) a,d.1,d.2.2.2⟩

theorem upperGap : iterate raise (4*lower+18) newHigh < UpperGhost.rounded := by
  have a := UpperShift.gap
  have b := UpperIter.gap.2.1
  have lo : 4*lower+18 ≤ count-2 := by omega
  obtain ⟨i,eq⟩ := Nat.exists_eq_add_of_le lo
  rw [eq,SafeGrowth.plus] at b
  have := UpperIter.many i (iterate raise (4*lower+18) newHigh)
  unfold newHigh at *
  omega

theorem diagonalGap :
    iterate (R 1) (4*lower+19) newHigh < UpperGhost.rounded := by
  have h : 4*lower+19 ≤ count-1 := by have := UpperShift.gap; omega
  have more : ∀ i, 4*lower+19 ≤ i →
      iterate (R 1) (4*lower+19) newHigh ≤ iterate (R 1) i newHigh := by
    intro i le
    induction i,le using Nat.le_induction with
    | base => exact le_rfl
    | succ i _ ih =>
      rw [SafeGrowth.last (R 1) i]
      exact ih.trans (PureLevels.grows 1 _)
  exact (more _ h).trans_lt UpperIter.gap.2.2.2

theorem interval :
    iterate climb (steps+1) lower < newLow ∧
    newLow ≤ TREE 3 ∧ TREE 3 ≤ newHigh ∧
    iterate raise (4*lower+18) newHigh < UpperGhost.rounded :=
  ⟨improve,lowerBound,UpperIter.enclosure.1,upperGap⟩

theorem arithmetic :
    fixedLow < newLow ∧ newLow ≤ TREE 3 ∧ TREE 3 ≤ newHigh ∧
    newHigh ≤ fixedHigh ∧ iterate CapIter.diagonal (4*rounds+19) fixedHigh < UpperGhost.rounded :=
  ⟨floor,lowerBound,UpperIter.enclosure.1,fixedGap.1,fixedGap.2.2⟩

theorem comparison :
    rounds ≤ steps ∧ iterate climb (steps+1) lower < newLow ∧
    newLow ≤ TREE 3 ∧ TREE 3 ≤ newHigh ∧
    iterate (R 1) (4*lower+19) newHigh < UpperGhost.rounded :=
  ⟨enough,improve,lowerBound,UpperIter.enclosure.1,diagonalGap⟩

#print axioms comparison
#print axioms lowerBound
#print axioms interval
#print axioms arithmetic
end TreeThree.Repeated
