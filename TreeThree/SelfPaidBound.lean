import TreeThree.SelfPaidRaise
import TreeThree.Repeated

/-! Invert the self-indexed comparison. One bounded search controls
the number of hypothetical shifts and the input simultaneously.
The final rounding retains precisely the values on the score grid
that satisfy the comparison. -/
namespace TreeThree.SelfPaid
open TreeResearch GlobalExchange Upper ExtraCap
open FriedmanOrderBridge (TREE)
open UpperShift (count)
open MarkerGrowth (iterate)
open UpperIter (raise cap)
open Bracket (score)
open Repeated (newHigh fixedHigh)
open SafeGrowth (iterSteps iterMono last plus)

def tax (x : Nat) := iterate raise (bonus x + x) x
def reduce (b : Nat) := score (Bracket.last (ClockMath.back tax b))
noncomputable def high := reduce newHigh
def arithmeticHigh := reduce fixedHigh

theorem taxMono : Monotone tax := by
  intro x y h
  exact (iterMono (g:=raise) (fun k => UpperIter.mono k) _ h).trans
    (iterSteps rises (Nat.add_le_add (bonusMono h) h))

theorem taxInv (b x : Nat) : tax x ≤ b ↔ x ≤ ClockMath.back tax b :=
  ClockMath.inverse taxMono (by rfl) (fun _ => UpperIter.many _ _) b x

theorem funded :
    iterate raise (count + TREE 3 + bonus (TREE 3)) (TREE 3) ≤ FourLabels.limit := by
  have pos : 0 < count + TREE 3 + bonus (TREE 3) := by have := ample; omega
  obtain ⟨hi,lo⟩ := UpperIter.bound pos (by
    intro h r
    obtain ⟨a,⟨p⟩,k⟩ := r
    exact (UpperShift.realRoom p (manyPaid p)).trans k)
  exact (iterMono (g:=raise) (fun e => UpperIter.mono e) _ hi).trans lo

theorem constraint : tax (TREE 3) ≤ newHigh := by
  have paid := funded
  rw [show count + TREE 3 + bonus (TREE 3) = bonus (TREE 3) + TREE 3 + count by omega,
    plus] at paid
  have recovered : tax (TREE 3) ≤ cap count :=
    (UpperIter.recoverMany count (UpperIter.start.trans (UpperIter.many _ _)) paid).1
  have lo : 7 ≤ cap count := by
    have := (UpperIter.start.trans (UpperIter.many _ _)).trans recovered
    omega
  have t : 1 ≤ TREE 3 := (show 1 ≤ 48 by decide).trans ample
  obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le' t
  unfold tax at recovered ⊢
  rw [eq,←Nat.add_assoc,last] at recovered ⊢
  exact Bracket.mono ((Bracket.inverse lo _).mp recovered)

theorem rounded {b : Nat} (h : tax (TREE 3) ≤ b) :
    TREE 3 ≤ reduce b ∧ tax (reduce b) ≤ b := by
  have fit := (taxInv _ _).mp h
  have big : 7 ≤ ClockMath.back tax b := by have := ample; omega
  refine ⟨?_,(taxInv _ _).mpr ((Bracket.inverse big _).mpr le_rfl)⟩
  rw [Bracket.formula] at fit ⊢
  exact Bracket.mono ((Bracket.inverse big _).mp fit)

theorem sharp {b : Nat} (h : tax (TREE 3) ≤ b) (j : Nat) :
    tax (score j) ≤ b ↔ score j ≤ reduce b := by
  have fit := (taxInv _ _).mp h
  have big : 7 ≤ ClockMath.back tax b := by have := ample; omega
  refine ⟨fun e => Bracket.mono ((Bracket.inverse big _).mp ((taxInv _ _).mp e)),?_⟩
  exact fun le => (taxMono le).trans (rounded h).2

theorem margin (x : Nat) :
    iterate raise (bonus x) x + 6*x ≤ tax x := by
  have gap (n y : Nat) : y+6*n ≤ iterate raise n y := by
    induction n with
    | zero => simp [iterate]
    | succ n ih =>
      rw [last,Nat.mul_succ]
      have := UpperIter.grow (iterate raise n y)
      omega
  rw [tax,plus]
  exact gap _ _

theorem upper : TREE 3 ≤ high := (rounded constraint).1

theorem gap : iterate raise (bonus high) high + 6*high ≤ newHigh :=
  (margin high).trans (rounded constraint).2

theorem strict : high < newHigh := by
  have := UpperIter.many (bonus high) high
  have := ample.trans upper
  have := gap
  omega

theorem exactGrid (j : Nat) : tax (score j) ≤ newHigh ↔ score j ≤ high :=
  sharp constraint j

theorem comparison :
    TREE 3 ≤ high ∧
    iterate raise (bonus high) high + 6*high ≤ newHigh ∧
    newHigh < tax (score (Bracket.last (ClockMath.back tax newHigh)+1)) := by
  refine ⟨upper,gap,?_⟩
  apply Nat.lt_of_not_le
  intro h
  have bad := (taxInv _ _).mp h
  have big : 7 ≤ ClockMath.back tax newHigh :=
    (show 7 ≤ TREE 3 by have := ample; omega).trans ((taxInv _ _).mp constraint)
  have := (Bracket.inverse big _).mp bad
  omega

theorem arithmetic :
    TREE 3 ≤ high ∧ high ≤ arithmeticHigh ∧
    iterate raise (bonus arithmeticHigh) arithmeticHigh + 6*arithmeticHigh ≤ fixedHigh ∧
    arithmeticHigh < fixedHigh := by
  have old := Repeated.fixedGap.1
  have h := constraint.trans old
  have upper' : TREE 3 ≤ arithmeticHigh := (rounded h).1
  have bound : high ≤ arithmeticHigh :=
    (sharp h _).mp ((rounded constraint).2.trans old)
  have more := (margin arithmeticHigh).trans (rounded h).2
  refine ⟨upper,bound,more,?_⟩
  have := UpperIter.many (bonus arithmeticHigh) arithmeticHigh
  have := ample.trans upper'
  omega

#print axioms constraint
#print axioms exactGrid
#print axioms upper
#print axioms strict
#print axioms comparison
#print axioms arithmetic
end TreeThree.SelfPaid
