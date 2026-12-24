import TreeThree.TaxLeapDouble

/-! Invert a second, nested diagonal. The comparison can retain every
outer level except the last, while each application of the seed chooses
its inner depth anew. The arithmetic versions contain no game maxima. -/
namespace TreeThree.TaxLeap.Diagonal
open FriedmanOrderBridge (TREE)
open SafeBound (base)
open MarkerGrowth (iterate)
open SafeGrowth (last)
open Hyper (op)
open Bracket (score)
open DoubleTax (iterCount rateMany)
open TaxNext (charge)

variable {x y b d : Nat}

def row (d : Nat) := op 40 d seed
def burst (x : Nat) := iterate inner (inner x) x
def reserve (d x : Nat) := iterate (row d) (row d x) x

theorem rowMany (d x : Nat) : x ≤ row d x := by
  cases d with
  | zero =>
    exact (show x ≤ 20*x by omega).trans
      (DoubleTax.grow (DiagonalNext.high seedFast (by decide : 20 ≤ 40)) x)
  | succ k =>
    have c := Hyper.sound (by decide : 20 ≤ 40) k seedFast
    exact (show x ≤ 20*x by omega).trans
      (DoubleTax.grow (DiagonalNext.big c (by decide : 20 ≤ 40)) x)

theorem dominates (d : Nat) (hx : 40 ≤ x) : inner x ≤ row d x := by
  have first : inner x ≤ seed x := by rw [seed,max_eq_right hx]; exact le_max_right _ _
  exact first.trans ((BoostNext.forward seedFast.1 (show 20 ≤ x by omega)
    (by decide : 1 ≤ 18)).trans (Hyper.advances (by decide : 20 ≤ 40) d seedFast (by omega)))

theorem chargeBound (d : Nat) (hx : 40 ≤ x) : chargeAt x ≤ row d x := by
  rw [chargeAt,max_eq_right hx]
  have le : depth x ≤ x := (Nat.div_le_self _ _).trans (Nat.sqrt_le_self x)
  exact (TaxNext.chargeDepth le hx).trans (dominates d hx)

theorem compareBurst (d : Nat) (hx : 40 ≤ x) : burst x ≤ reserve d x := by
  have track (k : Nat) : iterate inner k x ≤ iterate (row d) k x := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [last,last (row d)]
      have h := hx.trans (iterCount innerMany (Nat.zero_le k))
      exact (dominates d h).trans ((Hyper.fast (by decide : 20 ≤ 40) _ seedFast).2 ih)
  exact (track _).trans (iterCount (rowMany d) (dominates d hx))

theorem gapBound (hd : d+1 ≤ level x) (hx : 40 ≤ x) :
    chargeAt (chargeAt (reserve d x)) ≤ cost x := by
  have q : 40 ≤ reserve d x := hx.trans (iterCount (rowMany d) (Nat.zero_le _))
  have k := (chargeBound d (q.trans (TaxLeap.many _))).trans
    ((Hyper.fast (by decide : 20 ≤ 40) d seedFast).2 (chargeBound d q))
  have c := Hyper.sound (by decide : 20 ≤ 40) d seedFast
  have steps : iterate (row d) (row d x+2) x ≤ row (d+1) x :=
    (moreBound (Hyper.fast (by decide : 20 ≤ 40) d seedFast) hx).trans
      (DiagonalNext.bigger c (by decide) x)
  rw [last,last] at steps
  exact k.trans (steps.trans
    ((TaxNext.depthMono (by decide : 20 ≤ 40) seedFast hd (by omega)).trans (rateMany _)))

def reduce (b : Nat) := score (Bracket.last (ClockMath.back cost b))
noncomputable def high := reduce DoubleTax.high
def arithmeticHigh := reduce DoubleTax.arithmeticHigh

theorem inverse (b x : Nat) : cost x ≤ b ↔ x ≤ ClockMath.back cost b :=
  ClockMath.inverse mono (by rfl) many _ _

theorem rounded (h : cost (TREE 3) ≤ b) :
    TREE 3 ≤ reduce b ∧ cost (reduce b) ≤ b := by
  have fit := (inverse _ _).mp h
  have big : 7 ≤ ClockMath.back cost b := by have := DoubleTax.large; omega
  refine ⟨?_,(inverse _ _).mpr ((Bracket.inverse big _).mpr le_rfl)⟩
  rw [Bracket.formula] at fit ⊢
  exact Bracket.mono ((Bracket.inverse big _).mp fit)

theorem sharp (h : cost (TREE 3) ≤ b) (j : Nat) :
    cost (score j) ≤ b ↔ score j ≤ reduce b := by
  have fit := (inverse _ _).mp h
  have big : 7 ≤ ClockMath.back cost b := by have := DoubleTax.large; omega
  exact ⟨fun e => Bracket.mono ((Bracket.inverse big _).mp ((inverse _ _).mp e)),
    fun le => (mono le).trans (rounded h).2⟩

theorem upper : TREE 3 ≤ high := (rounded constraint).1
theorem gap : cost high ≤ DoubleTax.high := (rounded constraint).2

theorem exactGrid (j : Nat) : cost (score j) ≤ DoubleTax.high ↔ score j ≤ high :=
  sharp constraint j

theorem levelLarge (hx : TREE 3 ≤ x) : 1 ≤ level x :=
  (show 1 ≤ base by have := SafeBound.large; omega).trans
    (large.trans (Nat.div_le_div_right (Nat.sqrt_le_sqrt hx)))

theorem separation (h : cost (TREE 3) ≤ b) (old : chargeAt (TREE 3) ≤ b)
    (hd : d+1 ≤ level (reduce b)) : reserve d (reduce b) ≤ TaxLeap.reduce b := by
  have hx : 40 ≤ reduce b := by have := DoubleTax.large.trans (rounded h).1; omega
  have both := (gapBound hd hx).trans (rounded h).2
  have q : 40 ≤ reserve d (reduce b) := hx.trans (iterCount (rowMany d) (Nat.zero_le _))
  obtain ⟨j,e⟩ := DoubleTax.rateGrid (q.trans (TaxNext.runMany
    (depth (max 40 (reserve d (reduce b)))) _))
  change chargeAt (reserve d (reduce b)) = score j at e
  refine (TaxLeap.many _).trans ?_
  rw [e] at both ⊢
  exact (TaxLeap.sharp old _).mp both

theorem full : reserve (level high-1) high ≤ TaxLeap.high :=
  separation constraint TaxLeap.constraint (Nat.sub_add_cancel (levelLarge upper)).le

theorem initialArithmetic : TREE 3 ≤ arithmeticHigh :=
  (rounded (constraint.trans DoubleTax.arithmetic.2.1)).1

theorem arithmeticFull :
    reserve (level arithmeticHigh-1) arithmeticHigh ≤ TaxLeap.arithmeticHigh :=
  separation (constraint.trans DoubleTax.arithmetic.2.1)
    (TaxLeap.constraint.trans DoubleTax.arithmetic.2.1)
    (Nat.sub_add_cancel (levelLarge initialArithmetic)).le

theorem repeated : burst high ≤ TaxLeap.high :=
  (compareBurst _ (by have := DoubleTax.large.trans upper; omega)).trans full

theorem arithmeticRepeated : burst arithmeticHigh ≤ TaxLeap.arithmeticHigh :=
  (compareBurst _ (by have := DoubleTax.large.trans initialArithmetic; omega)).trans arithmeticFull

theorem strictBurst (hx : 40 ≤ x) : x < burst x :=
  (TaxNext.strictCharge x hx).trans_le
    (iterCount innerMany (show 1 ≤ inner x by have := innerMany x; omega))

theorem strict : high < TaxLeap.high :=
  (strictBurst (by have := DoubleTax.large.trans upper; omega)).trans_le repeated

theorem arithmetic :
    TREE 3 ≤ high ∧ high ≤ arithmeticHigh ∧
    cost arithmeticHigh ≤ DoubleTax.arithmeticHigh ∧
    arithmeticHigh < TaxLeap.arithmeticHigh := by
  have old := DoubleTax.arithmetic.2.1
  have h := constraint.trans old
  have cmp : high ≤ arithmeticHigh := (sharp h _).mp (gap.trans old)
  have lo : 40 ≤ arithmeticHigh := by have := DoubleTax.large.trans upper; omega
  exact ⟨upper,cmp,(rounded h).2,(strictBurst lo).trans_le arithmeticRepeated⟩

theorem scoreBurst (hx : 40 ≤ x) : iterate score x x ≤ burst x := by
  have track (k : Nat) : iterate score k x ≤ iterate inner k x := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [last,last inner]
      exact (Bracket.mono ih).trans
        (scoreBound _ (hx.trans (iterCount innerMany (Nat.zero_le _))))
  exact (track x).trans (iterCount innerMany (innerMany x))

theorem paid : iterate score high high ≤ TaxLeap.high :=
  (scoreBurst (by have := DoubleTax.large.trans upper; omega)).trans repeated

theorem arithmeticPaid : iterate score arithmeticHigh arithmeticHigh ≤ TaxLeap.arithmeticHigh :=
  (scoreBurst (by have := DoubleTax.large.trans initialArithmetic; omega)).trans arithmeticRepeated

#print axioms gapBound
#print axioms upper
#print axioms exactGrid
#print axioms full
#print axioms arithmeticFull
#print axioms repeated
#print axioms arithmeticRepeated
#print axioms strict
#print axioms arithmetic
#print axioms paid
#print axioms arithmeticPaid
end TreeThree.TaxLeap.Diagonal
