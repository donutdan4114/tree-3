import TreeThree.ShiftOrder
import TreeThree.ShiftGood
import TreeThree.ShiftCross

/-! Raising the tag-only move to a unary green root makes every marked
image contain the green-over-blue edge. It remains strictly smaller
than every other marked image, so no new comparison is created. -/
namespace TreeThree.ShiftBonus
open NativeBranches FundingShapes
open EJ (Has hasRoot into)
open Shift (Payload Clean Mark shape unitShape)
open T5 (frame arms)
open SevenArms (rise up)

def boost (v : Bi) : Mark → Bi
  | .root => unary C (unary B v)
  | x => unitShape v x

variable {w v A : Bi}

theorem contains (v : Bi) (x : Mark) : Enters (unary C (unary B v)) (boost v x) := by
  have row {n : Nat} (xs : Fin n → Bi) :
      Enters (unary C (unary B v)) (frame (unary B v) xs) :=
    rise (xs:=arms (unary B v) xs) (i:=0) (EChain.self _)
  cases x with
  | root => exact EChain.self _
  | plain | side | twin => exact row _

theorem tag (v : Bi) (x : Mark) : Enters (unary B v) (boost v x) :=
  into (up _) (contains v x)

theorem green (v : Bi) (x : Mark) : Enters (unary C (leaf B)) (boost v x) :=
  into (rise (xs:=fun _ : Fin 1 => unary B v) (i:=0) (hasRoot _)) (contains v x)

theorem large (q : Payload v) {n : Nat} (A : Bi) (xs : Fin n → Bi) :
    6 ≤ (frame (unary B v) (arms A xs)).nodes.length := by
  rw [T5.frameSize q.size]
  simp only [List.finRange,List.map_ofFn]
  simp only [List.ofFn_succ,T5.main,Function.comp_def,List.sum_cons]
  have : 0 < A.nodes.length := List.length_pos_of_mem A.root
  omega

private theorem small (q : Payload v) {n : Nat} (A : Bi) (xs : Fin n → Bi) :
    ¬ Enters (frame (unary B v) (arms A xs)) (boost v .root) := by
  intro e
  have h := (large q A xs).trans (EChain.mono e)
  rw [boost,T5.unarySize,q.size] at h
  contradiction

theorem reflect (p : Payload w) (q : Payload v) (x y : Mark)
    (e : Enters (boost v x) (boost v y)) : Enters (shape w false x) (shape w false y) := by
  have sub : Enters (unitShape v x) (boost v x) := by
    cases x with
    | root => exact up _
    | plain | side | twin => exact EChain.self _
  cases y with
  | plain | side | twin => exact ShiftOrder.unitReflect p q x _ (into sub e)
  | root =>
    cases x with
    | root => exact EChain.self _
    | plain xs _ => exact (small q (leaf B) xs e).elim
    | side xs _ X _ _ => exact (small q (unary C X) xs e).elim
    | twin xs _ => exact (small q (unary B v) xs e).elim

theorem cross (p : Payload w) (q : Payload v) (blue : Has A) (c : Clean A)
    (x : Mark) (e : Enters (unary C A) (boost v x)) : Enters A (shape w false x) := by
  cases x with
  | root => exact Shift.exchange p q blue c (GreensOrder.cancelUnary e)
  | plain | side | twin => exact ShiftCross.cross p q blue c _ e

#print axioms contains
#print axioms tag
#print axioms green
#print axioms reflect
#print axioms cross
end TreeThree.ShiftBonus
