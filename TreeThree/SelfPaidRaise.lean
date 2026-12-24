import TreeThree.SelfPaid

/-! The spare flag carries an open game. Its capacity dominates a
variable number of diagonal iterations of the previous inverse step. -/
namespace TreeThree.SelfPaid
open TreeResearch GlobalExchange Upper ExtraCap UpperShift
open FriedmanOrderBridge (TREE)
open MarkerGrowth (iterate)
open UpperIter (raise)
open ClockMath (binary binaryLarge closeLarge)
open SafeGrowth (gain iterSteps iterMono funds)
open GoucherRuns (weak weakGrow)
open T5Wide (Open)

def diagonal (x : Nat) := iterate raise x x
def bonus (x : Nat) := iterate diagonal (x/4) x

theorem rises (x : Nat) : x < raise x := by have := UpperIter.grow x; omega

theorem diagonalMono : Monotone diagonal := by
  intro x y h
  exact (iterMono (g:=raise) (fun r => UpperIter.mono r) x h).trans (iterSteps rises h)

theorem bonusMono : Monotone bonus := by
  intro x y h
  apply Nat.le_trans (iterMono (g:=diagonal) (fun r => diagonalMono r) (x/4) h)
  unfold bonus
  obtain ⟨i,hj⟩ := Nat.exists_eq_add_of_le (show x/4 ≤ y/4 by omega)
  rw [hj,SafeGrowth.plus]
  clear hj
  generalize iterate diagonal (x/4) y = z
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [SafeGrowth.last]; exact ih.trans (UpperIter.many _ _)

theorem forward {x : Nat} (h : 1 ≤ x) : raise x ≤ diagonal x :=
  iterSteps rises h

theorem bonusLong {x : Nat} (h : 4 ≤ x) : diagonal x ≤ bonus x := by
  unfold bonus
  generalize eq : x/4 = i
  induction i with
  | zero => omega
  | succ i ih =>
    rw [iterate]
    clear eq ih
    induction i with
    | zero => exact le_rfl
    | succ i ih => rw [SafeGrowth.last]; exact ih.trans (UpperIter.many _ _)

private theorem buffer {x t : Nat} (big : 1 ≤ x) (h : x+10 ≤ t) :
    raise x + x + 10 ≤ Cascade.close (binary t) := by
  have q := ClockMath.binaryMono (show x+6+4 ≤ t by omega)
  have k := UpperGhost.next (a:=x+6) (by omega)
  have a := binaryLarge (x+6)
  have u := scoreClose (t:=binary (x+6)) (by omega)
  have := closeLarge (binary (x+6))
  have := closeLarge (binary t)
  unfold raise
  omega

/-- Each one-colour game at a sufficiently large allowance absorbs
two applications of the original arithmetic rule. -/
theorem twice {x : Nat} (h : 40 ≤ x) : raise (raise x) ≤ weak x := by
  have b := Ternary.step (x-5) (by omega)
  rw [show x-5+3=x-2 by omega] at b
  have l : x-5 ≤ Ternary.finish (x-5) := Nat.le_add_right _ _
  have r := closeLarge (Ternary.finish (x-5) +
    peak (Ternary.finish (x-5)) BinarySplit.low)
  have room : x+10 ≤ Ternary.finish (x-2) := by omega
  have first := (buffer (by omega : 1 ≤ x) room).trans
    (ClockMath.closeMono (PhaseBounds.smallPhase _))
  have c := Ternary.step (x-2) (by omega)
  rw [show x-2+3=x+1 by omega] at c
  change raise x + x + 10 ≤ Cascade.close (Ternary.finish (x-2) +
    peak (Ternary.finish (x-2)) BinarySplit.low) at first
  have hi := UpperIter.grow x
  have more : raise x + 10 ≤ Ternary.finish (x+1) := by omega
  have second := ((buffer (by omega : 1 ≤ raise x) more).trans
    (ClockMath.closeMono (PhaseBounds.smallPhase _))).trans (Ternary.onward _)
  unfold weak
  omega

theorem diagonalGain {x : Nat} (h : 40 ≤ x) : diagonal x ≤ gain x := by
  let i := x/2
  have start : x ≤ iterate weak i 1 := by
    have q := funds (by unfold i; omega : 20 ≤ i)
    unfold gain at q
    unfold i at *
    omega
  have track (j : Nat) : iterate raise (2*j) x ≤ iterate weak j (iterate weak i 1) := by
    induction j with
    | zero => exact start
    | succ j ih =>
      rw [Nat.mul_succ,SafeGrowth.last,SafeGrowth.last raise,SafeGrowth.last weak]
      exact (UpperIter.mono (UpperIter.mono ih)).trans
        (twice (h.trans ((UpperIter.many _ _).trans ih)))
  have le : x ≤ 2*(x-i) := by unfold i; omega
  have g := (iterSteps rises (x:=x) le).trans (track (x-i))
  rw [←SafeGrowth.plus,show i+(x-i)=x by unfold i; omega] at g
  exact g

theorem capacity {x : Nat} (h : 48 ≤ x) : bonus x + 11 ≤ peak x Open := by
  let j := x/4
  let i := (x-8)/3 - j - 1
  have total : i + j + 1 = (x-8)/3 := by unfold i j; omega
  have start : x ≤ iterate gain i SafeBound.base := by
    have q := BoostNext.gainSteps Hyper.gainFast.1 SafeBound.large i
    have := SafeBoost.baseSize
    unfold i j at *
    omega
  have track (k : Nat) : iterate diagonal k x ≤ iterate gain (i+k) SafeBound.base := by
    induction k with
    | zero => exact start
    | succ k ih =>
      rw [←Nat.add_assoc,SafeGrowth.last,SafeGrowth.last gain]
      exact (diagonalMono ih).trans (diagonalGain ((show 40 ≤ x by omega).trans
        (start.trans (iterSteps SafeGrowth.rise (Nat.le_add_right i k)))))
  have upper : iterate gain (i+j+1) SafeBound.base ≤ peak x Open := by
    rw [total,OpenFormula.split (by omega)]
    exact (Nat.le_max_left _ _).trans ((funded (by omega : 8 ≤ x)).trans
      (Nat.le_add_right _ _))
  rw [SafeGrowth.last] at upper
  have cnt : bonus x ≤ iterate gain (i+j) SafeBound.base := track j
  have lo := start.trans (iterSteps SafeGrowth.rise (Nat.le_add_right i j))
  have := funds (by omega : 20 ≤ iterate gain (i+j) SafeBound.base)
  omega

theorem ample : 48 ≤ TREE 3 := by
  have k := SafeBound.lower
  unfold SafeBound.count at k
  omega

variable {a : Code} (p : Pool a 4)

theorem manyPaid :
    Paid a (p.tag 3) (UpperShift.count + TREE 3 + bonus (TREE 3)) :=
  paidMore p (capacity ample)

theorem raised :
    Paid a (p.tag 3) (UpperShift.count + TREE 3 + raise (TREE 3)) :=
  shorten (manyPaid p) (Nat.add_le_add_left
    ((forward (by have := ample; omega)).trans (bonusLong (by have := ample; omega))) _)

#print axioms twice
#print axioms diagonalGain
#print axioms manyPaid
#print axioms raised
end TreeThree.SelfPaid
