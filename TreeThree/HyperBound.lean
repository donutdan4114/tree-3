import TreeThree.HyperComparison
import TreeThree.HyperPlay

/-! A variable-depth lower bound. The depth, seed for each side
hierarchy, and initial value of the outer iteration all coincide. -/
namespace TreeThree.HyperBound
open TreeResearch GlobalExchange GoucherRuns
open SafeBound (base held)
open SafeBoost (credit)
open DGoal (F L)
open MarkerGrowth (iterate)
open HyperCompare (reps)
open FriedmanOrderBridge (TREE)

def cost (d : Nat) := Hyper.tax d (EChain.tag 2) 3
noncomputable def count := HyperCompare.count base (cost base)

theorem price (d : Nat) (pos : 0 < d) :
    cost d = 3*(d+3)*(d+3)+(d+3)+17 := by
  cases d with
  | zero => omega
  | succ d => exact Hyper.atSeed d

theorem fits (e k : Nat) : 8+e*((7+k)/e) ≤ 15+k := by
  have := Nat.mul_div_le (7+k) e
  omega

theorem play {d : Nat} (cut : d ≤ base) :
    iterate (Hyper.op base d SafeGrowth.gain) (reps (cost d)) base ≤
      peak (15+credit) DGoal.Safe := by
  have room : 8+cost d*reps (cost d) ≤ 15+credit := by
    rw [reps,held]
    exact fits _ _
  exact (Hyper.global SafeBound.large SafeSeed.seed cut _).trans (FundingTail.peakMono _ room)

theorem bothAt {d : Nat} (cut : d ≤ base) :
    HyperCompare.count d (cost d)+1 ≤ 5+min (DFour.residual F) (DFour.residual L) := by
  have add {x y z t : Nat} (a : x ≤ y) (b : 10+t+y ≤ z) : 14+t+x+1 ≤ 5+z := by omega
  exact add (play cut) (T5Wide.wide SafeBoost.loaded)

theorem lowerAt {d : Nat} (cut : d ≤ base) :
    HyperCompare.count d (cost d) + weak (HyperCompare.count d (cost d)) ≤ TREE 3 :=
  SafeBound.finish (SafeBound.clock (bothAt cut))

theorem both : count+1 ≤ 5+min (DFour.residual F) (DFour.residual L) :=
  bothAt (Nat.le_refl _)

theorem colour : count+1 ≤ FundingTail.W := SafeBound.clock (k:=count) both

theorem lower : count + weak count ≤ TREE 3 := SafeBound.finish (k:=count) colour

theorem comparison :
    DiagonalNext.count + weak DiagonalNext.count < HyperCompare.count 3 131 ∧
    HyperCompare.count 3 131 + weak (HyperCompare.count 3 131) < HyperCompare.count 144 64991 ∧
    HyperCompare.count 144 64991 + weak (HyperCompare.count 144 64991) < count ∧
    count + weak count ≤ TREE 3 :=
  ⟨HyperCompare.third,HyperCompare.wider,
    HyperCompare.variableDepth (Hyper.seedPos _) (Hyper.seedCap _ SafeBound.large),lower⟩

theorem gap : DiagonalNext.count + weak DiagonalNext.count + 20 < count := by
  obtain ⟨a,b,c,_⟩ := comparison
  have := HyperCompare.creditLarge
  have min : 14 + credit ≤ HyperCompare.count 3 131 := Nat.le_add_right _ _
  have := weakGrow DiagonalNext.count
  have := weakGrow (HyperCompare.count 3 131)
  have := weakGrow (HyperCompare.count 144 64991)
  omega

theorem large : DiagonalNext.count + weak DiagonalNext.count < count := by
  have := gap
  omega

#print axioms price
#print axioms play
#print axioms bothAt
#print axioms lowerAt
#print axioms both
#print axioms colour
#print axioms lower
#print axioms comparison
#print axioms gap
end TreeThree.HyperBound
