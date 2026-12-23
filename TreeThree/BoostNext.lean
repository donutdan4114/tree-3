import TreeThree.BoostNextMargin
import TreeThree.BoostNextCheap

/-! A hierarchy of finite marker replays followed by a diagonal replay.
In particular the entire SafeBoost guarantee can serve simultaneously
as the level, iteration count and input of a comparison function. -/
namespace TreeThree.BoostNext
open TreeResearch GlobalExchange GoucherRuns
open SafeBound (base hold held)
open SafeBoost (credit early)
open DGoal (F L)
open MarkerGrowth (iterate)
open FriedmanOrderBridge (TREE)

noncomputable def depth := hold ((7+credit)/29)
noncomputable def value (d : Nat) := iterate (jump base) d base
noncomputable def count := 14 + credit + value depth
noncomputable def prior := SafeBoost.count + weak SafeBoost.count
noncomputable def benchmark := iterate (power base prior) prior prior

theorem play {d t : Nat} (room : 8+29*d ≤ t) : value d ≤ peak t DGoal.Safe :=
  (global SafeBound.large SafeSeed.seed d).trans (FundingTail.peakMono _ room)

theorem both : count+1 ≤ 5+min (DFour.residual F) (DFour.residual L) := by
  have room : 8+29*depth ≤ 15+credit := by rw [depth,held]; omega
  have add {x y z t : Nat} (a : x ≤ y) (b : 10+t+y ≤ z) : 14+t+x+1 ≤ 5+z := by omega
  exact add (play room) (T5Wide.wide SafeBoost.loaded)

theorem colour : count+1 ≤ FundingTail.W := SafeBound.clock (k:=count) both

theorem lower : count + weak count ≤ TREE 3 := SafeBound.finish (k:=count) colour

theorem steps : 2^SafeBound.prior ≤ depth := by
  have b : SafeBound.prior+5 ≤ early+9 := by
    have := SafeBoost.amplified
    unfold early
    omega
  have q : 29*2^SafeBound.prior ≤ weak (early+9) := calc
    _ ≤ 2^5*2^SafeBound.prior := Nat.mul_le_mul_right _ (by decide)
    _ = 2^(SafeBound.prior+5) := by rw [Nat.add_comm SafeBound.prior,Nat.pow_add]
    _ ≤ 2^(early+9) := Nat.pow_le_pow_right (by decide) b
    _ ≤ _ := Spine.weakExp _ (by omega)
  rw [depth,held,SafeBoost.credit]
  omega

theorem enough : 20 ≤ depth := by
  have b := SafeBoost.priorSize
  have a : 2^5 ≤ 2^SafeBound.prior := Nat.pow_le_pow_right (by decide) (by omega)
  exact (show 20≤2^5 by decide).trans (a.trans steps)

theorem previous : prior+1 < value (depth-1) := by
  have b : 14+credit ≤ 19*SafeBoost.depth+25 := by
    rw [SafeBoost.depth,held]
    omega
  have c : SafeBoost.depth+2 ≤ 18*(depth-1) := by
    have h := enough
    rw [depth,held] at h
    rw [SafeBoost.depth,held,depth,held]
    omega
  exact margin SafeBoost.baseSize b c

theorem benchmarkLe : benchmark ≤ value depth := by
  have h := enough
  have r : value depth = jump base (value (depth-1)) := by
    unfold value
    conv => lhs; rw [show depth = depth-1+1 by omega, SafeGrowth.last]
  rw [r]
  exact (around SafeBound.large prior).trans (highLevel SafeBound.large previous)

theorem larger : prior < benchmark := by
  have h : 20 ≤ prior := by
    have b : 20 ≤ 2^SafeBound.prior := (show 20≤2^5 by decide).trans
      (Nat.pow_le_pow_right (by decide) (by have := SafeBoost.priorSize; omega))
    have := b.trans SafeBoost.steps
    unfold SafeBoost.depth at this
    rw [held] at this
    unfold prior SafeBoost.count
    omega
  exact Nat.lt_of_lt_of_le (by omega) (gainSteps (sound SafeBound.large prior).1 h prior)

theorem growth :
    prior < benchmark ∧ benchmark ≤ value depth ∧ value depth < count ∧
    count < count + weak count ∧ count + weak count ≤ TREE 3 :=
  ⟨larger,benchmarkLe,Nat.lt_add_of_pos_left (show 0 < 14+credit by omega),
    Nat.lt_add_of_pos_right ((Nat.zero_le count).trans_lt (weakGrow count)),lower⟩

theorem comparison :
    SafeBoost.count + weak SafeBoost.count < count + weak count ∧ count + weak count ≤ TREE 3 := by
  obtain ⟨a,b,c,d,e⟩ := growth
  exact ⟨((a.trans_le b).trans c).trans d,e⟩

#print axioms play
#print axioms both
#print axioms colour
#print axioms lower
#print axioms steps
#print axioms growth
#print axioms comparison
end TreeThree.BoostNext
