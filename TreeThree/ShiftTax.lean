import TreeThree.ShiftTaxFront

/-! Pay the old diagonal at an argument obtained by iterating the
endgame score as many times as the unknown full length. -/
namespace TreeThree.ShiftTax
open TaxLeap (start chargeFee)
open TaxLeap.Diagonal (jump level fast seedFast kernel cost fits prescale kernelMany many reach)
open Bracket (score)
open GlobalExchange (peak)
open FriedmanOrderBridge (TREE)
open MarkerGrowth (iterate)
open SafeGrowth (Low)
open SafeBound (base)
open Hyper (op gainFast)
open DiagonalNext (Fast)
open TaxNext (charge chargeMany chargeMono)
open DoubleTax (rate rateMany iterCount)
open SelfPaid (tax)
open T5Wide (Open)

variable {x d : Nat}

theorem headroom (hd : d = level x) (lo : 40 ≤ d) :
    start (d+2) + chargeFee (d+2) (d+1) marker 512 * 5 ≤ x := by
  have a : marker.nodes.length = 10 := by
    rw [marker,Hyper.stop,DiagonalNext.spikeSize,DiagonalNext.spikeSize,Hyper.gate,EChain.tagSize]
  have b : TaxLeap.Diagonal.marker.nodes.length = 13 := by
    rw [TaxLeap.Diagonal.marker,Hyper.stop,DiagonalNext.spikeSize,DiagonalNext.spikeSize,
      Hyper.gate,EChain.tagSize]
  apply Nat.le_trans _ (TaxLeap.Diagonal.headroom hd lo)
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  rw [chargeFee,chargeFee,Hyper.tax,Hyper.tax,Hyper.gate,Hyper.gate,
    DiagonalNext.spikeSize,DiagonalNext.spikeSize,DiagonalNext.spikeSize,DiagonalNext.spikeSize,a,b]
  have e := Nat.mul_le_mul_left (d+4) (show (d+4)*10+1 ≤ (d+4)*13+1 by omega)
  omega

theorem capacity (hd : d = level x) (enough : base ≤ d) (hx : 40 ≤ x) :
    tax (rate (cost x)) + 11 ≤ peak x Low := by
  have lo : 40 ≤ d := by have := SafeBoost.baseSize; omega
  let F := op (d+2) (d+1) jump
  have mon : Monotone F := (Hyper.fast (by omega : 20 ≤ d+2) (d+1) fast).2
  have bound : base ≤ d+2 := by omega
  have k : kernel x ≤ F (F (d+2)) := by
    rw [kernel,←hd]
    exact (TaxNext.depthMono (by decide : 20 ≤ 40) seedFast (Nat.le_succ d) (by omega)).trans
      ((fits bound (d+1) x).trans (mon (reach hd lo)))
  have c : cost x ≤ F (F (F (d+2))) :=
    (TaxNext.rateBound (by omega : 20 ≤ d+1) (hx.trans (kernelMany _))).trans
      ((prescale bound _ _).trans (mon k))
  have r : rate (cost x) ≤ F (F (F (F (d+2)))) :=
    (TaxNext.rateBound (by omega : 20 ≤ d+1) (hx.trans (many _))).trans
      ((prescale bound _ _).trans (mon c))
  have lastPay : tax (rate (cost x))+11 ≤ iterate F 5 (d+2) :=
    (TaxNext.tail (by omega : 20 ≤ d+1) ((hx.trans (many _)).trans (rateMany _))).trans
      ((prescale bound _ _).trans (mon r))

  exact lastPay.trans ((global (by omega : 21 ≤ d+2) (by omega : d+1 < d+2) 5).trans
    (FundingTail.peakMono _ (headroom hd lo)))

theorem constraint : cost (bill (TREE 3)) ≤ DoubleTax.high := by
  have enough : base ≤ level (bill (TREE 3)) := TaxLeap.Diagonal.large.trans
    (Nat.div_le_div_right (Nat.sqrt_le_sqrt (billMany (TREE 3))))
  have big : 40 ≤ bill (TREE 3) := by have := DoubleTax.large.trans (billMany _); omega
  apply TaxNext.recover (big.trans (many _)) (DoubleTax.rateGrid (big.trans (kernelMany _)))
  rw [OpenFormula.split (by have := DoubleTax.large; omega)]
  exact (capacity rfl enough big).trans ((concatenate DoubleTax.large).trans (Nat.le_add_right _ _))

theorem affordable : bill (TREE 3) ≤ TaxLeap.Diagonal.high := by
  have pos : 0 < TREE 3 := by have := DoubleTax.large; omega
  have h := constraint
  have aux {x : Nat} (p : 0 < x) (ok : cost (bill x) ≤ DoubleTax.high) :
      bill x ≤ TaxLeap.Diagonal.high := by
    cases x with
    | zero => contradiction
    | succ n =>
      rw [bill,SafeGrowth.last] at ok ⊢
      exact (TaxLeap.Diagonal.exactGrid _).mp ok
  exact aux pos h

def reduce (b : Nat) := score (Bracket.last (ClockMath.back bill b))
noncomputable def high := reduce TaxLeap.Diagonal.high
def arithmeticHigh := reduce TaxLeap.Diagonal.arithmeticHigh

theorem inverse (b x : Nat) : bill x ≤ b ↔ x ≤ ClockMath.back bill b :=
  ClockMath.inverse billMono rfl billMany b x

theorem rounded {b : Nat} (h : bill (TREE 3) ≤ b) :
    TREE 3 ≤ reduce b ∧ bill (reduce b) ≤ b := by
  have fit := (inverse _ _).mp h
  have big : 7 ≤ ClockMath.back bill b := by have := DoubleTax.large; omega
  refine ⟨?_,(inverse _ _).mpr ((Bracket.inverse big _).mpr le_rfl)⟩
  rw [Bracket.formula] at fit ⊢
  exact Bracket.mono ((Bracket.inverse big _).mp fit)

theorem sharp {b : Nat} (h : bill (TREE 3) ≤ b) (j : Nat) :
    bill (score j) ≤ b ↔ score j ≤ reduce b := by
  have fit := (inverse _ _).mp h
  have big : 7 ≤ ClockMath.back bill b := by have := DoubleTax.large; omega
  exact ⟨fun e => Bracket.mono ((Bracket.inverse big _).mp ((inverse _ _).mp e)),
    fun le => (billMono le).trans (rounded h).2⟩

theorem upper : TREE 3 ≤ high := (rounded affordable).1
theorem paid : iterate score high high ≤ TaxLeap.Diagonal.high := (rounded affordable).2

theorem exactGrid (j : Nat) : bill (score j) ≤ TaxLeap.Diagonal.high ↔ score j ≤ high :=
  sharp affordable j

theorem grows (big : 6 ≤ x) : x < bill x := by
  have g := ClockMath.closeLarge x
  rw [←ExtraCap.scoreClose big] at g
  exact (show x < score x by omega).trans_le
    (DoubleTax.iterCount Bracket.grows (by omega : 1 ≤ x))

theorem strict : high < TaxLeap.Diagonal.high :=
  (grows (by have := DoubleTax.large.trans upper; omega)).trans_le paid

theorem arithmetic :
    TREE 3 ≤ high ∧ high ≤ arithmeticHigh ∧
    bill arithmeticHigh ≤ TaxLeap.Diagonal.arithmeticHigh ∧
    arithmeticHigh < TaxLeap.Diagonal.arithmeticHigh := by
  have old := TaxLeap.Diagonal.arithmetic.2.1
  have h := affordable.trans old
  have cmp : high ≤ arithmeticHigh := (sharp h _).mp (paid.trans old)
  have lo : 6 ≤ arithmeticHigh := by have := DoubleTax.large.trans upper; omega
  exact ⟨upper,cmp,(rounded h).2,(grows lo).trans_le (rounded h).2⟩

theorem arithmeticPaid : iterate score arithmeticHigh arithmeticHigh ≤ TaxLeap.Diagonal.arithmeticHigh :=
  arithmetic.2.2.1

#print axioms capacity
#print axioms constraint
#print axioms upper
#print axioms paid
#print axioms exactGrid
#print axioms strict
#print axioms arithmetic
#print axioms arithmeticPaid
end TreeThree.ShiftTax
