import TreeThree.ShiftPhase
import TreeThree.ShiftOne
import TreeThree.Narrow

/-! Changing the start of either residual game by a single turn
is enough to compare both rows against the absolute TREE(3) clock. -/
namespace TreeThree.ShiftBounds
open TreeResearch GlobalExchange
open FundingShapes (B unary)
open Small (Bi)
open OpeningLift (anyTree)
open Seven (permit)
open ClockMath (binary binaryLarge closeMono closeLarge)
open MarkerGrowth (iterate)
open CombReplay (tower)
open Bracket (score)
open FriedmanOrderBridge (TREE)

variable {p Y q Z : Bi} {w v : FundingShapes.Bi} {t : Nat}

noncomputable def value (p Y : Bi) (w : FundingShapes.Bi) (t : Nat) :=
  peak t (permit anyTree p Y (unary B w) 0 0)

theorem full (r : Shift.Order p Y w) (s : Shift.Order q Z v) (large : 4 ≤ t) :
    value p Y w t + 4 ≤ value q Z v (t+1) :=
  ShiftPhase.full r s large (ShiftOne.step r s (by omega))

theorem amplified (r : Shift.Order p Y w) (s : Shift.Order q Z v) (large : 4 ≤ t) :
    Cascade.close (binary (t+value p Y w t+5)) ≤ t+1+value q Z v (t+1) :=
  ShiftPhase.amplified r s large (ShiftOne.step r s (by omega))

theorem exponential (r : Shift.Order p Y w) (s : Shift.Order q Z v) (large : 4 ≤ t) :
    2^(value p Y w t) ≤ value q Z v (t+1) :=
  ShiftPhase.exponential r s large (ShiftOne.step r s (by omega))

private theorem exactTree : TREE 3 = 7 + max
    (value DGoal.F Fifth.chain5 (DPrelude.green 2) 8)
    (value DGoal.L Fifth.stars5 T5.forkTop 8) := Seventh.tree

theorem winner : ∃ p Y w, Shift.Order p Y w ∧ TREE 3 = 7+value p Y w 8 := by
  have h := exactTree
  rcases le_total (value DGoal.F Fifth.chain5 (DPrelude.green 2) 8)
      (value DGoal.L Fifth.stars5 T5.forkTop 8) with le|le
  · exact ⟨DGoal.L,Fifth.stars5,T5.forkTop,.inr ⟨rfl,rfl,rfl⟩,by omega⟩
  exact ⟨DGoal.F,Fifth.chain5,DPrelude.green 2,.inl ⟨rfl,rfl,rfl⟩,by omega⟩

theorem bound8 (r : Shift.Order p Y w) : 7+value p Y w 8 ≤ TREE 3 := by
  have h := exactTree
  rcases r with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega

theorem bound7 (r : Shift.Order p Y w) :
    7+peak 7 (permit anyTree p Y (unary B w) 0 0)+4 ≤ TREE 3 := by
  have f : value p Y w 7 + 4 ≤ value p Y w 8 := full (t:=7) r r (by decide)
  have h := bound8 r
  change 7+value p Y w 7+4 ≤ TREE 3
  omega

theorem exp7 (r : Shift.Order p Y w) : 7+2^(value p Y w 7) ≤ TREE 3 :=
  (Nat.add_le_add_left (exponential (t:=7) r r (by decide)) 7).trans (bound8 r)

theorem score9 (s : Shift.Order q Z v) :
    score (binary (TREE 3+6))+1 ≤ 9+value q Z v 9 := by
  obtain ⟨p,Y,w,r,h⟩ := winner
  have g := amplified (t:=8) r s (by decide)
  have lo := (binaryLarge (TREE 3+6)).1
  rw [show 8+value p Y w 8+5=TREE 3+6 by omega] at g
  rw [ExtraCap.scoreClose (by omega)]
  exact g

/-- The eight spare iterations pay the difference between the
score and the length of the shifted continuation. -/
theorem jumpMany (s : Shift.Order q Z v) {n : Nat}
    (gap : TREE 3+1+n+8 < 2*binary (TREE 3+6)) :
    iterate tower n (TREE 3) < value q Z v 9 := by
  have init := ScoreGrowth.start.trans BoostWindow.floorU
  have size := closeLarge (TREEn.u 0)
  rw [← ExtraCap.scoreClose (by omega), ← Bracket.formula] at size
  have big := ScoreGrowth.many (b:=binary (TREE 3+6)) (n:=n+8) init (by omega)
  rw [← Bracket.formula, SafeGrowth.plus] at big
  have more := GoucherRuns.iterGrow tower
    (fun x => (show x < x+2 by omega).trans_le (TowerResidues.grow x)) 8
    (iterate tower n (TREE 3))
  have cap := score9 s
  omega

/-- The inner binary clock alone already supplies more iterations
than the absolute TREE(3) clock. -/
theorem jumpBinary (s : Shift.Order q Z v) :
    iterate tower (binary (TREE 3+6)+TREE 3) (TREE 3) < value q Z v 9 := by
  have big : 7 ≤ TREE 3 := by have := exactTree; omega
  have lo := (binaryLarge (TREE 3+2)).2 (by omega)
  have mid := closeLarge (binary (TREE 3+2))
  have unroll : binary (TREE 3+6) = 4 + Cascade.close (binary (TREE 3+2)) := by
    unfold binary
    rw [ClockMath.nest.eq_1,if_pos (by omega),show TREE 3+6-(3+1)=TREE 3+2 by omega]
  exact jumpMany s (by omega)

theorem jump (s : Shift.Order q Z v) :
    iterate tower (TREE 3) (TREE 3) < peak 9 (permit anyTree q Z (unary B v) 0 0) := by
  have lo := (binaryLarge (TREE 3+6)).1
  exact jumpMany s (by omega)

#print axioms full
#print axioms amplified
#print axioms bound7
#print axioms jumpBinary
#print axioms jump
end TreeThree.ShiftBounds
