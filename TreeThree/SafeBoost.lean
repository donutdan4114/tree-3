import TreeThree.SafeBound
import TreeThree.SafeLead
import TreeThree.T5Wide

/-! Use a shorter first phase that leaves one arbitrary low arm. The
variable starting budget permits far more iterations of the jump. -/
namespace TreeThree.SafeBoost
open TreeResearch GlobalExchange GoucherRuns SafeGrowth
open SafeBound (base value hold held prior)
open DGoal (Safe F L)
open MarkerGrowth (iterate)
open FriedmanOrderBridge (TREE)

noncomputable def bank (t : Nat) := iterate gain ((t-8)/3) base
noncomputable def second := bank (12+base)
noncomputable def third := bank (16+base+second)
noncomputable def early := 6+base+second+third
noncomputable def credit := early + weak (early+9)
noncomputable def depth := hold ((7+credit)/19)
noncomputable def count := 14 + credit + value depth

theorem budget {t : Nat} (big : 8 ≤ t) : bank t ≤ peak t Low :=
  (ramp (show 0 < base by have := SafeBound.large; omega) SafeSeed.seed ((t-8)/3)).trans
    (FundingTail.peakMono _ (by omega))

theorem first : early ≤ peak 10 Safe :=
  SafeLead.triple (SafeSeed.seed.trans (FundingTail.peakMono Low (by decide : 8 ≤ 9)))
    (budget (by omega : 8 ≤ 12+base)) (budget (by omega : 8 ≤ 16+base+second))

theorem loaded : credit ≤ peak 10 T5Wide.Open := SafeCredit.extend (t:=9) first

theorem both : count+1 ≤ 5+min (DFour.residual F) (DFour.residual L) := by
  have room : 8+19*depth ≤ 15+credit := by rw [depth,held]; omega
  have add {x y z t : Nat} (a : x ≤ y) (b : 10+t+y ≤ z) : 14+t+x+1 ≤ 5+z := by omega
  exact add (SafeBound.play room) (T5Wide.wide loaded)

theorem colour : count+1 ≤ FundingTail.W := SafeBound.clock (k:=count) both

theorem lower : count + weak count ≤ TREE 3 := SafeBound.finish (k:=count) colour

theorem baseSize : 249 ≤ base := by
  have := HighFan.sizes.1
  unfold base HighFan.count
  omega

theorem priorSize : 8589934594 ≤ prior := by
  have b := baseSize
  unfold base at b
  have a := Spine.weakExp HighFan.count (by omega)
  have p : 8589934594 ≤ 2^HighFan.count :=
    (show 8589934594 ≤ 2^34 by decide).trans
      (Nat.pow_le_pow_right (by decide) (by omega : 34 ≤ HighFan.count))
  exact (p.trans a).trans (Nat.le_add_left _ _)

theorem amplified : prior < second := by
  have b := baseSize
  exact SafeBound.compareFirst.trans_le
    (iterSteps rise (by omega : 9 ≤ (12+base-8)/3))

theorem steps : 2^prior ≤ depth := by
  have b : prior+5 ≤ early+9 := by
    have := amplified
    unfold early
    omega
  have q : 19*2^prior ≤ weak (early+9) := calc
    _ ≤ 2^5*2^prior := Nat.mul_le_mul_right _ (by decide)
    _ = 2^(prior+5) := by rw [Nat.add_comm prior,Nat.pow_add]
    _ ≤ 2^(early+9) := Nat.pow_le_pow_right (by decide) b
    _ ≤ _ := Spine.weakExp _ (by omega)
  rw [depth,held,credit]
  omega

theorem deeper : SafeBound.rounds < depth := by
  have b := priorSize
  have a : 2^30 ≤ 2^prior := Nat.pow_le_pow_right (by decide) (by omega : 30 ≤ prior)
  have le := a.trans steps
  rw [SafeBound.rounds,held]
  omega

theorem growth :
    SafeBound.count + weak SafeBound.count < value depth ∧
    value depth < count ∧ count < count + weak count ∧ count + weak count ≤ TREE 3 := by
  have lo := SafeBound.large
  have a : prior < value SafeBound.rounds := by
    obtain ⟨a,b,c,_⟩ := SafeBound.growth
    exact (a.trans_le b).trans c
  have gap {n x : Nat} (big : 8589934594 ≤ x) (large : 20 ≤ n) :
      8589934593+x + weak (8589934593+x) < jump n x := by
    have g := funds (show 20 ≤ x by omega)
    have h := gainMono (show 8589934593+x ≤ gain x by omega)
    have w := gainWeak (8589934593+x) (by omega)
    have sz := weakGrow (8589934593+x)
    have f := funds (show 20 ≤ gain (gain x) by omega)
    have r : gain (gain (gain x)) ≤ jump n x :=
      jumpReach large (by omega) (k:=3) (d:=1) (by decide)
    omega
  have g := gap (priorSize.trans a.le) lo
  have le : jump base (value SafeBound.rounds) ≤ value depth := by
    have c := moreJumps lo (show 2 ≤ base by omega) (show SafeBound.rounds+1 ≤ depth from deeper)
    rw [last] at c
    exact c
  exact ⟨g.trans_le le,Nat.lt_add_of_pos_left (show 0 < 14+credit by omega),
    Nat.lt_add_of_pos_right ((Nat.zero_le count).trans_lt (weakGrow count)),lower⟩

theorem comparison :
    SafeBound.count + weak SafeBound.count < count+weak count ∧ count+weak count ≤ TREE 3 := by
  obtain ⟨a,b,c,d⟩ := growth
  exact ⟨(a.trans b).trans c,d⟩

#print axioms loaded
#print axioms both
#print axioms steps
#print axioms colour
#print axioms lower
#print axioms growth
#print axioms comparison
end TreeThree.SafeBoost
