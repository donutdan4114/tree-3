import TreeThree.TaxLeapBudget

/-! Invert an input-dependent depth and round down to an endgame score.
Both upper bounds absorb iteration of the entire previous charge, with
that same charge used to set the count. -/
namespace TreeThree.TaxLeap
open FriedmanOrderBridge (TREE)
open SafeBound (base)
open MarkerGrowth (iterate)
open SafeGrowth (last)
open Bracket (score)
open TaxNext (charge chargeMany chargeMono strictCharge)
open DoubleTax (iterCount)

variable {x y b d : Nat}

theorem many (x : Nat) : x ≤ chargeAt x := chargeMany _ _

theorem mono : Monotone chargeAt := by
  intro x y h
  rw [chargeAt,chargeAt]
  by_cases e : 40 ≤ y
  · exact (chargeMono _ h).trans (TaxNext.chargeDepth (depthMono (max_le_max le_rfl h)) e)
  rw [max_eq_left (by omega : x ≤ 40),max_eq_left (by omega : y ≤ 40)]
  exact chargeMono _ h

def reduce (b : Nat) := score (Bracket.last (ClockMath.back chargeAt b))
noncomputable def high := reduce DoubleTax.high
def arithmeticHigh := reduce DoubleTax.arithmeticHigh

theorem inverse (b x : Nat) : chargeAt x ≤ b ↔ x ≤ ClockMath.back chargeAt b :=
  ClockMath.inverse mono (TaxNext.chargeZero _) many _ _

theorem rounded (h : chargeAt (TREE 3) ≤ b) :
    TREE 3 ≤ reduce b ∧ chargeAt (reduce b) ≤ b := by
  have fit := (inverse _ _).mp h
  have big : 7 ≤ ClockMath.back chargeAt b := by have := DoubleTax.large; omega
  refine ⟨?_,(inverse _ _).mpr ((Bracket.inverse big _).mpr le_rfl)⟩
  rw [Bracket.formula] at fit ⊢
  exact Bracket.mono ((Bracket.inverse big _).mp fit)

theorem sharp (h : chargeAt (TREE 3) ≤ b) (j : Nat) :
    chargeAt (score j) ≤ b ↔ score j ≤ reduce b := by
  have fit := (inverse _ _).mp h
  have big : 7 ≤ ClockMath.back chargeAt b := by have := DoubleTax.large; omega
  exact ⟨fun e => Bracket.mono ((Bracket.inverse big _).mp ((inverse _ _).mp e)),
    fun le => (mono le).trans (rounded h).2⟩

theorem upper : TREE 3 ≤ high := (rounded constraint).1
theorem gap : chargeAt high ≤ DoubleTax.high := (rounded constraint).2

theorem exactGrid (j : Nat) : chargeAt (score j) ≤ DoubleTax.high ↔ score j ≤ high :=
  sharp constraint j

theorem burstGrid (d : Nat) (hx : 40 ≤ x) : ∃ j, burst d x = score j := by
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ charge d x by
    have := chargeMany d x; omega)
  rw [burst,e,last]
  exact DoubleTax.rateGrid ((hx.trans (iterCount (chargeMany d) (Nat.zero_le k))).trans
    (TaxNext.runMany _ _))

theorem separation (hd : d ≤ base) (h : chargeAt (TREE 3) ≤ b) (old : charge d (TREE 3) ≤ b) :
    burst d (reduce b) ≤ TaxNext.reduce d b := by
  have larger := (rounded h).1
  have fit : d+2 ≤ depth (reduce b) := (Nat.add_le_add_right hd 2).trans
    (sufficient.trans (depthMono larger))
  have big : 40 ≤ reduce b := by have := DoubleTax.large; omega
  have hh := (rounded h).2
  rw [chargeAt,max_eq_right big] at hh
  have g := (growth fit big).trans hh
  obtain ⟨j,e⟩ := burstGrid d big
  rw [e] at g ⊢
  exact (TaxNext.sharp old _).mp g

theorem repeated : burst base high ≤ TaxNext.high :=
  separation le_rfl constraint (TaxNext.constraint SafeBound.large le_rfl)

theorem arithmeticRepeated : burst TaxNext.depth arithmeticHigh ≤ TaxNext.arithmeticHigh :=
  separation TaxNext.depthRange.2 (constraint.trans DoubleTax.arithmetic.2.1)
    ((TaxNext.constraint TaxNext.depthRange.1 TaxNext.depthRange.2).trans DoubleTax.arithmetic.2.1)

theorem strictBurst (d : Nat) (hx : 40 ≤ x) : x < burst d x :=
  (strictCharge d hx).trans_le (iterCount (chargeMany d) (show 1 ≤ charge d x by
    have := chargeMany d x; omega))

theorem strict : high < TaxNext.high :=
  (strictBurst base (by have := DoubleTax.large.trans upper; omega)).trans_le repeated

theorem arithmetic :
    TREE 3 ≤ high ∧ high ≤ arithmeticHigh ∧
    chargeAt arithmeticHigh ≤ DoubleTax.arithmeticHigh ∧
    arithmeticHigh < TaxNext.arithmeticHigh := by
  have old := DoubleTax.arithmetic.2.1
  have h := constraint.trans old
  have cmp : high ≤ arithmeticHigh := (sharp h _).mp (gap.trans old)
  have lo : 40 ≤ arithmeticHigh := by have := DoubleTax.large.trans upper; omega
  exact ⟨upper,cmp,(rounded h).2,(strictBurst _ lo).trans_le arithmeticRepeated⟩

theorem scoreBound (d : Nat) (hx : 40 ≤ x) : score x ≤ charge d x := by
  have basic : score x ≤ UpperIter.raise x :=
    Bracket.mono ((Nat.le_add_right x 6).trans (ClockMath.binaryLarge _).1)
  have t : UpperIter.raise x ≤ SelfPaid.tax x :=
    iterCount (g:=UpperIter.raise) (fun y => (SelfPaid.rises y).le)
      (show 1 ≤ SelfPaid.bonus x+x by omega)
  exact basic.trans (t.trans ((DoubleTax.once hx).trans (DoubleTax.rateMono (TaxNext.runMany _ _))))

theorem scoreBurst (d : Nat) (hx : 40 ≤ x) : iterate score x x ≤ burst d x := by
  have track (k : Nat) : iterate score k x ≤ iterate (charge d) k x := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [last,last (charge d)]
      exact (Bracket.mono ih).trans
        (scoreBound d (hx.trans (iterCount (chargeMany d) (Nat.zero_le _))))
  exact (track x).trans (iterCount (chargeMany d) (chargeMany d x))

theorem paid : iterate score high high ≤ TaxNext.high :=
  (scoreBurst base (by have := DoubleTax.large.trans upper; omega)).trans repeated

theorem arithmeticPaid : iterate score arithmeticHigh arithmeticHigh ≤ TaxNext.arithmeticHigh :=
  (scoreBurst TaxNext.depth (by
    have := DoubleTax.large.trans (upper.trans arithmetic.2.1); omega)).trans arithmeticRepeated

#print axioms exactGrid
#print axioms upper
#print axioms strict
#print axioms repeated
#print axioms arithmeticRepeated
#print axioms arithmetic
#print axioms paid
#print axioms arithmeticPaid
end TreeThree.TaxLeap
