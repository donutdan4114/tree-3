import TreeThree.TaxLeapPlan
import TreeThree.TaxLeapJump

/-! Four repetitions buy the full old charge at depth floor(sqrt x / 4)
once this depth reaches the old seed. The first repetition reaches x+1,
the second pays a variable number of applications of the chosen operation
and the final two cover the cost of the two older inverse calculations. -/
namespace TreeThree.TaxLeap
open GlobalExchange (peak)
open FriedmanOrderBridge (TREE)
open MarkerGrowth (iterate)
open SafeGrowth (gain gainWeak last)
open SafeBound (base)
open Hyper (op gainFast)
open TaxNext (step charge chargeMany)
open DoubleTax (rate rateMany)
open SelfPaid (tax)
open T5Wide (Open)

def depth (x : Nat) := Nat.sqrt x / 4
def chargeAt (x : Nat) := charge (depth (max 40 x)) x

variable {d x : Nat}

theorem depthMono : Monotone depth := fun _ _ h => Nat.div_le_div_right (Nat.sqrt_le_sqrt h)

theorem sufficient : base+2 ≤ depth (TREE 3) := by
  have l := TaxNext.available
  have m := Nat.lt_two_pow_self (n:=base)
  unfold depth
  omega

theorem headroom (hd : d = depth x) (lo : 40 ≤ d) :
    start (d+2) + chargeFee (d+2) (d+1) (EChain.tag 2) 3 * 4 ≤ x := by
  have budget : 4*d ≤ Nat.sqrt x := by unfold depth at hd; omega
  have cap := Nat.le_sqrt.mp budget
  have quad := Nat.mul_le_mul_right d lo
  change 8+3*(d+2)+(HyperBound.cost (d+1)+3*(d+2))*4 ≤ x
  rw [HyperBound.price (d+1) (by omega)]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc] at *
  rw [Nat.mul_left_comm d 4] at cap
  rw [Nat.mul_comm d 4, Nat.mul_left_comm d 4]
  omega

theorem square {k : Nat} (h : 40 ≤ k) : (4*k)*(4*k) ≤ 2^k := by
  induction k,h using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    rw [Nat.pow_succ,Nat.mul_succ,Nat.add_mul,Nat.mul_add,Nat.mul_add]
    have := Nat.mul_le_mul_left (4*k) (show 12 ≤ 4*k by omega)
    omega

theorem reach (hd : d = depth x) (lo : 40 ≤ d) :
    x+1 ≤ op (d+2) (d+1) gain (d+2) := by
  have a : Nat.sqrt x + 1 ≤ 4*(d+2) := by unfold depth at hd; omega
  have b := (Nat.succ_le_succ_sqrt x).trans ((Nat.mul_le_mul a a).trans (square (by omega)))
  have g := b.trans ((Spine.weakExp (d+2) (by omega)).trans (gainWeak _ (by omega)))
  exact g.trans ((BoostNext.forward gainFast.1 (show 20 ≤ d+2 by omega)
    (by decide : 1 ≤ 18)).trans
    (Hyper.advances (by omega : 20 ≤ d+2) (d+1) gainFast (by omega)))

theorem compare (lo : base ≤ d) (y : Nat) :
    op base (d+1) gain y ≤ op (d+2) (d+1) gain y :=
  TaxNext.transfer SafeBound.large (by omega) _ gainFast gainFast (fun _ => le_rfl) _

theorem capacity (hd : d = depth x) (enough : base ≤ d) (hx : 40 ≤ x) :
    tax (rate (charge d x)) + 11 ≤ peak x Open := by
  have lo : 40 ≤ d := by have := SafeBoost.baseSize; omega
  let F := op (d+2) (d+1) gain
  have mon : Monotone F := (Hyper.fast (by omega : 20 ≤ d+2) (d+1) gainFast).2
  have b : charge d x ≤ F (F (d+2)) :=
    (oneJump d hx).trans ((Nat.le_add_right _ 2).trans
      ((TaxNext.stepBound (by omega : 20 ≤ d+1) x).trans
        ((compare enough _).trans (mon (reach hd lo)))))
  have c : rate (charge d x) ≤ F (F (F (d+2))) :=
    (TaxNext.rateBound (by omega : 20 ≤ d+1) (hx.trans (chargeMany d _))).trans
      ((compare enough _).trans (mon b))
  have lastPay : tax (rate (charge d x))+11 ≤ iterate F 4 (d+2) :=
    (TaxNext.tail (by omega : 20 ≤ d+1) ((hx.trans (chargeMany d _)).trans (rateMany _))).trans
      ((compare enough _).trans (mon c))
  have enoughBudget := headroom hd lo
  rw [OpenFormula.split (by omega)]
  exact lastPay.trans (((global (by omega : 21 ≤ d+2) (by omega : d+1 < d+2) 4).trans
    (FundingTail.peakMono _ enoughBudget)).trans (Nat.le_add_right _ _))

theorem constraint : chargeAt (TREE 3) ≤ DoubleTax.high := by
  have h : 40 ≤ TREE 3 := by have := DoubleTax.large; omega
  rw [chargeAt,max_eq_right h]
  have lo : base ≤ depth (TREE 3) := by have := sufficient; omega
  exact TaxNext.recover (h.trans (chargeMany (depth (TREE 3)) _))
    (DoubleTax.rateGrid (h.trans (TaxNext.runMany _ _))) (capacity rfl lo h)

#print axioms sufficient
#print axioms headroom
#print axioms reach
#print axioms capacity
#print axioms constraint
end TreeThree.TaxLeap
