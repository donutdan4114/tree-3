import TreeThree.TaxLeapDiagonal

/-! An arithmetic operation with both the outer depth and every inner
depth chosen by the current argument. -/
namespace TreeThree.TaxLeap.Diagonal
open GlobalExchange (peak)
open FriedmanOrderBridge (TREE)
open MarkerGrowth (iterate)
open SafeGrowth (gain gainWeak last)
open SafeBound (base)
open Hyper (op gainFast)
open DiagonalNext (Fast)
open TaxNext (charge chargeMany chargeMono)
open DoubleTax (rate rateMany iterCount)
open SelfPaid (tax)
open T5Wide (Open)

def inner (x : Nat) := charge x x
def seed (x : Nat) := max (3*x+1) (inner (max 40 x))
def level (x : Nat) := Nat.sqrt x / 16
def kernel (x : Nat) := op 40 (level x) seed x
def cost (x : Nat) := rate (kernel x)

variable {d x y : Nat}

theorem innerMany (x : Nat) : x ≤ inner x := chargeMany _ _

theorem seedFast : Fast seed := by
  refine ⟨fun _ _ => le_max_left _ _,?_⟩
  intro a b h
  have le : max 40 a ≤ max 40 b := max_le_max le_rfl h
  exact max_le_max (by omega) ((chargeMono _ le).trans (TaxNext.chargeDepth le (le_max_left _ _)))

theorem seedMany (x : Nat) : x ≤ seed x := (show x ≤ 3*x+1 by omega).trans (le_max_left _ _)

theorem liftSeed (h : base ≤ x) : seed x ≤ jump x := by
  have hx : 40 ≤ x := by have := SafeBoost.baseSize; omega
  rw [seed,max_eq_right hx]
  exact max_le (fast.1 _ (by omega)) (achieve h)

theorem fits {n : Nat} (le : base ≤ n) (d x : Nat) :
    op 40 d seed x ≤ op n d jump x := by
  have b : 40 ≤ base := by have := SafeBoost.baseSize; omega
  exact (TaxNext.transfer (by decide : 20 ≤ 40) b d seedFast seedFast
    (fun _ => le_rfl) _).trans
    (TaxNext.transfer SafeBound.large le _ seedFast fast (fun h => liftSeed h) _)

theorem prescale {n : Nat} (le : base ≤ n) (d x : Nat) :
    op base d gain x ≤ op n d jump x :=
  TaxNext.transfer SafeBound.large le _ gainFast fast (fun h =>
    (BoostNext.forward gainFast.1 (SafeBound.large.trans h) (by decide : 1 ≤ 18)).trans
      (advances (SafeBound.large.trans h))) _

theorem large : base ≤ level (TREE 3) := by
  have q := TaxNext.available
  have a := Nat.lt_two_pow_self (n:=base-1)
  have b := SafeBound.large
  rw [show 2^base = 2^(base-1)*2 by
    conv => lhs; rw [show base=base-1+1 by omega,Nat.pow_succ]] at q
  unfold level
  omega

theorem headroom (hd : d = level x) (lo : 40 ≤ d) :
    start (d+2) + chargeFee (d+2) (d+1) marker 512 * 5 ≤ x := by
  have budget : 16*d ≤ Nat.sqrt x := by unfold level at hd; omega
  have cap := Nat.le_sqrt.mp budget
  have quad := Nat.mul_le_mul_right d lo
  have size : marker.nodes.length = 13 := by
    rw [marker,Hyper.stop,DiagonalNext.spikeSize,DiagonalNext.spikeSize,Hyper.gate,EChain.tagSize]
  rw [Nat.mul_comm _ 5,start,chargeFee,Hyper.tax,Hyper.gate,DiagonalNext.spikeSize,
    DiagonalNext.spikeSize,size]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc] at *
  rw [Nat.mul_left_comm d 16] at cap
  rw [Nat.mul_comm d 13,Nat.mul_left_comm d 13]
  omega

theorem square {k : Nat} (h : 40 ≤ k) : (16*k)*(16*k) ≤ 2^k := by
  induction k,h using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    rw [Nat.pow_succ,Nat.mul_succ,Nat.add_mul,Nat.mul_add,Nat.mul_add]
    have := Nat.mul_le_mul_left (16*k) (show 48 ≤ 16*k by omega)
    omega

theorem reach (hd : d = level x) (lo : 40 ≤ d) :
    x ≤ op (d+2) (d+1) jump (d+2) := by
  have a : Nat.sqrt x + 1 ≤ 16*(d+2) := by unfold level at hd; omega
  have b := (Nat.succ_le_succ_sqrt x).trans ((Nat.mul_le_mul a a).trans (square (by omega)))
  have g := b.trans ((Spine.weakExp (d+2) (by omega)).trans (gainWeak _ (by omega)))
  have h : 20 ≤ d+2 := by omega
  have c := (BoostNext.forward gainFast.1 h (by decide : 1 ≤ 18)).trans (advances h)
  exact (Nat.le_succ x).trans (g.trans (c.trans
    ((BoostNext.forward fast.1 h (by decide : 1 ≤ 18)).trans
      (Hyper.advances h (d+1) fast h))))

theorem kernelMany (x : Nat) : x ≤ kernel x := by
  suffices ∀ k, x ≤ op 40 k seed x from this _
  intro k
  cases k with
  | zero =>
    exact (show x ≤ 20*x by omega).trans
      (DoubleTax.grow (DiagonalNext.high seedFast (by decide : 20 ≤ 40)) x)
  | succ k =>
    have c := Hyper.sound (by decide : 20 ≤ 40) k seedFast
    exact (show x ≤ 20*x by omega).trans
      (DoubleTax.grow (DiagonalNext.big c (by decide : 20 ≤ 40)) x)

theorem mono : Monotone cost := by
  intro a b h
  have le : level a ≤ level b := Nat.div_le_div_right (Nat.sqrt_le_sqrt h)
  have f := (Hyper.fast (by decide : 20 ≤ 40) (level a) seedFast).2 h
  apply DoubleTax.rateMono
  by_cases v : 20 ≤ b
  · exact f.trans (TaxNext.depthMono (by decide : 20 ≤ 40) seedFast le v)
  have small : Nat.sqrt b < 5 := Nat.sqrt_lt.mpr (by omega)
  have eq : level b = 0 := by unfold level; omega
  rw [kernel,kernel,show level a=level b by omega]
  exact (Hyper.fast (by decide : 20 ≤ 40) (level b) seedFast).2 h

theorem many (x : Nat) : x ≤ cost x := (kernelMany x).trans (rateMany _)

theorem capacity (hd : d = level x) (enough : base ≤ d) (hx : 40 ≤ x) :
    tax (rate (cost x)) + 11 ≤ peak x Open := by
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
  rw [OpenFormula.split (by omega)]
  exact lastPay.trans (((global (by omega : 21 ≤ d+2) (by omega : d+1 < d+2) 5).trans
    (FundingTail.peakMono _ (headroom hd lo))).trans (Nat.le_add_right _ _))

theorem constraint : cost (TREE 3) ≤ DoubleTax.high := by
  have h : 40 ≤ TREE 3 := by have := DoubleTax.large; omega
  exact TaxNext.recover (h.trans (many _))
    (DoubleTax.rateGrid (h.trans (kernelMany _))) (capacity rfl large h)

#print axioms fits
#print axioms headroom
#print axioms mono
#print axioms capacity
#print axioms constraint
end TreeThree.TaxLeap.Diagonal
