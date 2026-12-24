import TreeThree.UpperGhostRoom
import TreeThree.CapFinal

/-! The earlier upper endpoint inverted K rounds of the endgame.
The new bound takes the inverse binary clock all the way down to its
input, which bounds the entire game with six turns to spare. -/
namespace TreeThree.UpperGhost
open FriedmanOrderBridge (TREE)
open MultiOrder (W)
open BinarySplit (v)
open ClockMath (binary back binaryInv binaryLarge closeLarge)
open MarkerGrowth (iterate)
open Bracket (score)
open CapIter (advance diagonal cap ceiling)
open CapHeight (rounds)

def top := FourLabels.middle - 6
def rounded := score (Bracket.last top)

theorem upper : TREE 3 ≤ top ∧ top + 6 = FourLabels.middle := by
  unfold top
  have h := middle
  omega

theorem rounding : TREEn.u 0 ≤ Bracket.last top ∧ TREE 3 ≤ rounded ∧ rounded ≤ top := by
  have h := upper.1
  rw [Bracket.formula] at h
  have lo : 7 ≤ top := by
    have := CapIter.start
    have := Bracket.grows (TREEn.u 0)
    omega
  have k := (Bracket.inverse lo _).mp h
  exact ⟨k,Bracket.formula.le.trans (Bracket.mono k),(Bracket.inverse lo _).mpr le_rfl⟩

/-- Even the old inversion count is tiny relative to this ceiling. -/
theorem large : 16*rounds + 30 ≤ FourLabels.middle := by
  have fit : 15 ≤ W 0 := by
    have := MultiOrder.large 0
    have := DecimalReduction.magnitude
    omega
  have a := HighInsert.extraHigh (by omega : 13 ≤ W 0-2)
  have b := HighInsert.extraHigh (by omega : 13 ≤ W 0-1)
  rw [CapHeight.eight,show W 0-2+1=W 0-1 by omega] at a
  rw [CapHeight.eight,show W 0-1+1=W 0 by omega] at b
  have low : W 0-2 ≤ Ternary.finish (W 0-2) := Nat.le_add_right _ _
  have lim : Ternary.finish (W 0) ≤ TREEn.u 0 := by
    rw [←LowFork.atV]
    exact Nat.le_add_right _ _
  have growth := closeLarge (TREEn.u 0)
  have start := CapIter.start
  rw [←ExtraCap.scoreClose (by omega),←Bracket.formula] at growth
  have := middle
  omega

theorem next {a} (ha : 1 ≤ a) : binary (a+4) = 4 + Cascade.close (binary a) := by
  unfold binary
  rw [ClockMath.nest.eq_1,if_pos (by omega),show a+4-(3+1)=a by omega]

theorem steps {a : Nat} (lo : 10 ≤ a) (k : Nat) :
    iterate advance k (binary a) = binary (a+4*k) := by
  induction k with
  | zero => simp [iterate]
  | succ k ih =>
    rw [SafeGrowth.last,ih,Nat.mul_succ,←Nat.add_assoc,next (by omega),advance]
    have := (binaryLarge (a+4*k)).1
    rw [←ExtraCap.scoreClose (by omega)]
    omega

/-- A starting index a where the binary clock already exceeds x
pays for one diagonal every four turns. -/
theorem track {x a : Nat} (lo : 10 ≤ a) (lt : x < binary a) (k : Nat) :
    iterate diagonal k x < score (binary (a+4*k)) := by
  induction k with
  | zero => simpa [iterate] using lt.trans_le (Bracket.grows (binary a))
  | succ k ih =>
    rw [SafeGrowth.last,Nat.mul_succ,←Nat.add_assoc,next (by omega)]
    have h := (binaryLarge (a+4*k)).1
    rw [←ExtraCap.scoreClose (by omega)]
    exact (CapIter.diagonalMono ih.le).trans_lt ((CapIter.jump (by omega)).trans_le
      (Bracket.mono (by omega)))

/-- A comparison with any earlier number k of complete inversions. -/
theorem margin {x a k n : Nat} (lo : 10 ≤ a) (lt : x < binary a)
    (budget : a + 4*n + 4*k ≤ FourLabels.middle) :
    iterate diagonal n x < ceiling k := by
  have hi : binary (a+4*n+4*k) ≤ FourLabels.top := (binaryInv _ _).mpr budget
  rw [←steps (by omega)] at hi
  have init := (binaryLarge (a+4*n)).1
  have enough := (CapIter.recover (by omega) k hi).1
  exact (track lo lt n).trans_le (Bracket.mono enough)

def seed := max 10 (back binary FourLabels.middle + 1)
def repetitions (m k s : Nat) := (m - 4*k - s) / 4

private theorem seedFits {m : Nat} (hd : 128 ≤ m) :
    max 10 (back binary m + 1) ≤ m / 4 := by
  let t := m / 4 - 12
  have eq : m / 4 = t+12 := by unfold t; omega
  have fast : m < binary (m / 4) := by
    have enough : 1 ≤ t := by unfold t; omega
    rw [eq,show t+12=t+8+4 by omega,next (by omega)]
    have a := closeLarge (binary (t+8))
    have b := closeLarge (binary (t+4))
    have c := closeLarge (binary t)
    have d := (binaryLarge t).1
    have f : binary (t+8) = 4 + Cascade.close (binary (t+4)) := next (by omega)
    have g := next enough
    omega
  have le : back binary m < m / 4 :=
    Nat.lt_of_not_le (fun h => Nat.not_le_of_gt fast ((binaryInv _ _).mpr h))
  omega

theorem seedSmall : seed ≤ FourLabels.middle / 4 :=
  seedFits (by have := large; have := CapHeight.plenty; omega)

private theorem room {m k s : Nat} (lo : 16*k+30 ≤ m) (fit : s ≤ m/4) :
    m/8 ≤ repetitions m k s ∧ s + 4*repetitions m k s + 4*k ≤ m := by
  unfold repetitions
  omega

theorem count : FourLabels.middle / 8 ≤ repetitions FourLabels.middle rounds seed :=
  (room large seedSmall).1

private theorem seedGrow (m : Nat) : m < binary (max 10 (back binary m + 1)) := by
  apply Nat.lt_of_not_le
  intro le
  have := (binaryInv _ _).mp le
  omega

theorem gap : iterate diagonal (repetitions FourLabels.middle rounds seed) FourLabels.middle <
    ceiling rounds :=
  margin (a:=seed) (x:=FourLabels.middle) (Nat.le_max_left _ _) (seedGrow FourLabels.middle)
    (room large seedSmall).2

theorem applyGap {x n : Nat} (limit : x ≤ FourLabels.middle)
    (k : n ≤ repetitions FourLabels.middle rounds seed) :
    iterate diagonal n x < ceiling rounds := by
  have mono {a b : Nat} (h : a ≤ b) :
      iterate diagonal a x ≤ iterate diagonal b x := by
    induction b,h using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih =>
      rw [SafeGrowth.last]
      exact ih.trans (CapIter.diagonalUp _)
  exact ((mono k).trans (SafeGrowth.iterMono (g:=diagonal)
    (fun h => CapIter.diagonalMono h) _ limit)).trans_lt gap

theorem strict : top < ceiling rounds := applyGap (n:=0) (Nat.sub_le _ _) (Nat.zero_le _)

theorem jump : iterate diagonal (FourLabels.middle / 8) top < ceiling rounds :=
  applyGap (Nat.sub_le _ _) count

theorem roundedJump : iterate diagonal (FourLabels.middle / 8) rounded < ceiling rounds :=
  applyGap (rounding.2.2.trans (Nat.sub_le _ _)) count

#print axioms upper
#print axioms rounding
#print axioms margin
#print axioms count
#print axioms gap
#print axioms strict
#print axioms jump
#print axioms roundedJump
end TreeThree.UpperGhost
