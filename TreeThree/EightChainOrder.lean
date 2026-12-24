import TreeThree.EightChainSingle
import TreeThree.EightChainPrefix

/-! Reflection after encoding mixed forests by a chain and protecting
pure forests by a green leaf. In a one-arm pure forest the leaf goes
under the arm's root. In a longer pure forest it becomes another arm. -/
namespace TreeThree.EightChain
open NativeBranches FundingShapes EJ
open T5 (frame arms pair)
open Greens (gs)
open Shift (Payload Clean)
open ShiftReplay (Moves)
open MixedOrder (Fits main larger frameEnter frameMatch)
open EightGreen (noTag toTag greenArms)
open Small (E hit)

variable {w X Y A : Bi} {n m : Nat} {xs : Fin n → Bi} {ys : Fin m → Bi}

noncomputable def Item.after : Item w → Bi
  | .low X _ _ => unary C X
  | .bare => unary B w
  | .empty => frame (unary B w) (gs 0)
  | .single X _ => pair (unary B w) (plus X)
  | .many xs _ _ => frame (unary B w) (arms (leaf C) xs)
  | .blue X _ _ n => frame (unary B w) (arms X (runs n))

theorem oneBlue (p : Payload w) (c : ¬ Has X) (ok : Clean Y ∨ Y = unary B w)
    (e : Enters (pair (unary B w) (plus X)) (frame (unary B w) (arms Y (runs m)))) :
    Enters (pair (unary B w) X) (frame (unary B w) (arms Y (gs m))) := by
  obtain ⟨f,_,sub⟩ := blueMatch p ok e
  have sc : Enters (plus X) (arms Y (runs m) (f 0)) := sub 0
  cases eq : f 0 using Fin.cases with
  | zero =>
    rw [eq] at sc
    exact oneEnter 0 (into (plusSub c) sc)
  | succ i =>
    rw [eq] at sc
    exact oneEnter (Fin.succ (⟨i.val,by omega⟩ : Fin m)) (plusStem c _ sc)

theorem oneMany (p : Payload w) (c : ¬ Has X) (d : ∀ i, ¬ Has (ys i))
    (e : Enters (pair (unary B w) (plus X)) (frame (unary B w) (arms (leaf C) ys))) :
    Enters (pair (unary B w) X) (frame (unary B w) ys) := by
  obtain ⟨j,cmp⟩ := oneMatch p (greenArms d) e
  cases j using Fin.cases with
  | zero =>
    have le : (plus X).nodes.length ≤ 1 := EChain.mono cmp
    rw [plusSize c] at le
    have : 0 < X.nodes.length := List.length_pos_of_mem X.root
    omega
  | succ j => exact oneEnter j (into (plusSub c) cmp)

theorem plusPure (c : ¬ Has X) (i : Fin 1) : ¬ Has ((fun _ : Fin 1 => plus X) i) :=
  plusClear c

theorem reflect (p : Payload w) {i j : Item w} (cmp : Enters i.after j.after) :
    Enters i.before j.before := by
  cases i with
  | low X b c =>
    cases j with
    | low => exact GreensOrder.cancelUnary cmp
    | bare | empty => exact into (SevenArms.up X) cmp
    | single Y d => exact into (toTag b (plusPure d) cmp) (main _)
    | many ys d => exact into (toTag b (greenArms d) cmp) (main _)
    | blue => exact lowBlue b cmp
  | bare =>
    cases j with
    | low _ _ c => exact ((ShiftGood.unitClean c).avoid p cmp).elim
    | bare => exact cmp
    | empty | single | many | blue => exact main _
  | empty =>
    cases j with
    | low _ _ c => exact ((ShiftGood.unitClean c).avoid p (into (main _) cmp)).elim
    | bare => exact cmp
    | empty | single | many | blue => exact emptySub _ _
  | single X c =>
    cases j with
    | low _ _ d => exact ((ShiftGood.unitClean d).avoid p (into (main _) cmp)).elim
    | bare => exact (larger p.size _ cmp).elim
    | empty =>
      have : 1 ≤ 0 := (frameMatch p.size (noTag emptyClear) cmp).le
      contradiction
    | single Y d =>
      obtain ⟨_,e⟩ := oneMatch p (plusPure d) cmp
      exact oneEnter 0 (plusReflect c d e)
    | many ys d => exact oneMany p c d cmp
    | blue _ _ ok => exact oneBlue p c ok cmp
  | many xs c two =>
    cases j with
    | low _ _ d => exact ((ShiftGood.unitClean d).avoid p (into (main _) cmp)).elim
    | bare => exact (larger p.size _ cmp).elim
    | empty => exact (manyNotFew p emptyClear two (by decide) cmp).elim
    | single Y d => exact (manyNotFew p (plusPure d) two (by decide) cmp).elim
    | many ys d =>
      exact frameEnter (MixedOrder.cancel (frameMatch p.size (noTag (greenArms d)) cmp)) _
    | blue _ _ ok => exact (manyNotBlue p ok two cmp).elim
  | blue X b =>
    cases j with
    | low _ _ d => exact ((ShiftGood.unitClean d).avoid p (into (main _) cmp)).elim
    | bare => exact (larger p.size _ cmp).elim
    | empty => exact (blueNotPure p b emptyClear cmp).elim
    | single Y d => exact (blueNotPure p b (plusPure d) cmp).elim
    | many ys d => exact (blueNotPure p b (greenArms d) cmp).elim
    | blue _ _ ok => exact blueReflect p b ok cmp

theorem fee (p : Payload w) (i : Item w) :
    i.after.nodes.length ≤ i.before.nodes.length + 1 := by
  cases i with
  | low => rw [Item.before,Item.after,T5.unarySize]
  | bare | empty => exact Nat.le_succ _
  | single X c =>
    rw [Item.after,Item.before,T5Wide.pairSize p.size,T5Wide.pairSize p.size,plusSize c]
    omega
  | many =>
    rw [Item.after,Item.before,costArm p]
    exact Nat.le_refl _
  | blue =>
    rw [Item.after,Item.before,blueSize p]
    exact Nat.le_succ _

theorem valid {u v : Small.Bi} (r : Shift.Order u v w) (i : Item w) :
    Moves u v w (real i.after) := by
  cases i with
  | low _ b c => exact ShiftGood.unitLow r c b
  | bare => exact ShiftGood.valid r .root
  | empty => exact Eight.plain r _ emptyClear
  | single X c => exact Eight.plain r _ (plusPure c)
  | many xs c => exact Eight.plain r _ (greenArms c)
  | blue X b ok n => exact blueValid r b ok n

theorem safe (p : Payload w) (i : Item w) : Safe w i.after := by
  cases i with
  | low _ _ c => exact safeFree ((ShiftGood.unitClean c).avoid p)
  | bare => exact ⟨larger p.size _,larger p.size _⟩
  | empty => exact safePure p emptyClear
  | single X c => exact safePure p (plusPure c)
  | many xs c => exact safePure p (greenArms c)
  | blue _ _ ok n => exact blueAvoid p ok n

end TreeThree.EightChain
