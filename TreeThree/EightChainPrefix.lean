import TreeThree.EightChainBlue

/-! The new ninth move, with a blue leaf and a green fork beside
the tag, cannot enter any of the protected forests. -/
namespace TreeThree.EightChain
open NativeBranches FundingShapes EJ
open T5 (frame arms pair forkTop)
open Greens (gs)
open Shift (Payload Clean)
open ShiftReplay (Moves)
open MixedOrder (Fits main larger frameEnter frameMatch)
open EightGreen (shortMatch armLimit noTag)
open Small (E hit)

variable {u v : Small.Bi} {w X Y A : Bi} {n m k : Nat} {xs : Fin n → Bi} {ys : Fin m → Bi}

def Safe (w T : Bi) :=
  ¬ Enters (EightCover.shape (unary B w) .bgg) T ∧ ¬ Enters (split (unary B w)) T

theorem safeFree (h : ¬ Enters (unary B w) X) : Safe w X :=
  ⟨fun e => h (into (main _) e),fun e => h (into (main _) e)⟩

theorem safePure (p : Payload w) (pureY : ∀ j, ¬ Has (ys j)) :
    Safe w (frame (unary B w) ys) :=
  ⟨blueNotPure p (EChain.self (leaf B)) pureY,blueNotPure p (EChain.self (leaf B)) pureY⟩

theorem forkClear : ¬ Has forkTop := (show Shift.Payload forkTop from .inr rfl).clear

theorem splitValid (r : Shift.Order u v w) :
    Eight.permit hit u v w .bgg (real (split (unary B w))) ∧
      (real (split (unary B w))).n = 9 := by
  refine ⟨⟨Eight.blue r _ _ (fun _ => forkClear) (EChain.self _) Eight.cleanB,?_⟩,?_⟩
  · intro cmp
    have e : Enters (EightCover.shape (unary B w) .bgg) (split (unary B w)) :=
      (NativeBranches.exact ..).mpr cmp
    have le : 3 ≤ 2 := (ShiftOrder.single r.payload (Eight.cleanB.avoid r.payload)
      (ys:=fun _ : Fin 1 => forkTop) (fun _ => forkClear) e).le
    contradiction
  change (frame (unary B w) (arms (leaf B) (fun _ : Fin 1 => forkTop))).nodes.length = 9
  rw [T5.frameSize r.payload.size]
  decide

theorem oneEnter (i : Fin n) (e : Enters X (xs i)) :
    Enters (pair w X) (frame w xs) :=
  frameEnter ⟨fun _ => i,fun _ _ _ => Subsingleton.elim (α:=Fin 1) _ _,fun _ => e⟩ _

theorem oneMatch (p : Payload w) (pureY : ∀ j, ¬ Has (ys j))
    (e : Enters (pair (unary B w) X) (frame (unary B w) ys)) :
    ∃ j, Enters X (ys j) := by
  obtain ⟨f,_,sub⟩ := frameMatch p.size (noTag pureY) e
  exact ⟨f 0,sub 0⟩

theorem manyNotBlue (p : Payload w) (ok : Clean Y ∨ Y = unary B w) (two : 2 ≤ n) :
    ¬ Enters (frame (unary B w) (arms (leaf C) xs))
      (frame (unary B w) (arms Y (runs m))) := by
  intro e
  have le : n+1 ≤ min m 1 + 1 := (blueMatch p ok e).le
  omega

theorem manyNotFew (p : Payload w) (pureY : ∀ j, ¬ Has (ys j)) (two : 2 ≤ n) (small : m ≤ 1) :
    ¬ Enters (frame (unary B w) (arms (leaf C) xs)) (frame (unary B w) ys) := by
  intro e
  have le : n+1 ≤ m := (frameMatch p.size (noTag pureY) e).le
  omega

theorem emptySub (w : Bi) (xs : Fin n → Bi) : Enters (frame w (gs 0)) (frame w xs) :=
  frameEnter ⟨Fin.elim0,fun {i} => i.elim0,fun i => i.elim0⟩ _

theorem emptyClear : ∀ i, ¬ Has (gs 0 i) := fun i => i.elim0

end TreeThree.EightChain
