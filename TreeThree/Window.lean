import TreeThree.OpeningOne
import TreeThree.AfterBand

/-! Convert a certified colour-game clock to an interval for u.
One side charges an explicit noncomb continuation. A second side uses
every possible monochrome continuation and inverts the known endgame. -/
namespace TreeThree.Window
open TreeResearch GlobalExchange Bracket GoucherRuns
open FriedmanOrderBridge (TREE)

noncomputable def earlyAt (n : Nat) :=
  max Bracket.low (Bootstrap.noncomb (n-2) (n+1))

noncomputable def floorAt (n : Nat) :=
  max (earlyAt n) (last (n + weak n - 1)+1)

abbrev top := SingleCeiling.high

theorem exactTests {n : Nat} (large : 8 ≤ n) (x : Nat) :
    floorAt n ≤ x ∧ x ≤ top ↔
      earlyAt n ≤ x ∧ n + weak n ≤ score x ∧ score x ≤ SingleCeiling.limit := by
  have cap : 8 ≤ SingleCeiling.limit := enough.trans (BandTail.lower.trans OpeningOne.upper)
  have lo := inverse (by omega : 7 ≤ n + weak n - 1) x
  have hi := inverse (by omega : 7 ≤ SingleCeiling.limit) x
  unfold floorAt top SingleCeiling.high
  omega

theorem fit {n : Nat} (large : 8 ≤ n) (clock : n+1 ≤ FundingTail.W) :
    floorAt n ≤ TREEn.u 0 ∧ TREEn.u 0 ≤ top := by
  rw [exactTests large,←formula]
  refine ⟨Nat.max_le.mpr ⟨Bracket.interval.1, Bootstrap.floor_at
    (clock.trans (MultiOrder.funded 0)) (by omega) (by omega)⟩,?_,OpeningOne.upper⟩
  rw [FriedmanOrderBridge.TREE_eq_native]
  have cap := FundingTail.protect (fun _ => True)
  have tail := FundingTail.peakMono (fun _ : Tree 1 => True) clock
  unfold weak
  omega

theorem sandwich {n : Nat} (large : 8 ≤ n) (clock : n+1 ≤ FundingTail.W) :
    Bracket.low ≤ floorAt n ∧ n + weak n ≤ score (floorAt n) ∧
    score (floorAt n) ≤ TREE 3 ∧ TREE 3 ≤ score top ∧
    score top ≤ score OpeningCeiling.high := by
  obtain ⟨a,b⟩ := fit large clock
  have h := (exactTests large (floorAt n)).mp ⟨Nat.le_refl _,a.trans b⟩
  rw [formula]
  exact ⟨(Nat.le_max_left _ _).trans h.1,h.2.1,mono a,mono b,
    mono (OpeningOne.interval.2.2.trans Trim.interval.2.2)⟩

noncomputable def raised := floorAt AfterBand.count

theorem largeCount : Bracket.target < AfterBand.count := by
  obtain ⟨a,b,c,d,_⟩ := AfterBand.distance
  have le : AfterBand.prior ≤ AfterBand.prior * 2^AfterBand.prior :=
    Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  exact le.trans_lt (a.trans_le (b.trans (c.trans d.le)))

theorem interval : raised ≤ TREEn.u 0 ∧ TREEn.u 0 ≤ top :=
  fit (enough.trans largeCount.le) AfterBand.colour

theorem bounds :
    Bracket.low ≤ raised ∧ AfterBand.count + weak AfterBand.count ≤ score raised ∧
    score raised ≤ TREE 3 ∧ TREE 3 ≤ score top ∧ score top ≤ score OpeningCeiling.high :=
  sandwich (enough.trans largeCount.le) AfterBand.colour

#print axioms exactTests
#print axioms fit
#print axioms sandwich
#print axioms bounds
end TreeThree.Window
