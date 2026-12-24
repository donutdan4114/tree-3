import TreeThree.NineMixPack

/-! Cancel the tag and then recover the unique blue arm together
with an independent matching of its companions. -/
namespace TreeThree.NineMix
open NativeBranches FundingShapes EJ
open T5 (frame arms pair)
open MixedOrder (Fits frameEnter)
open Shift (Clean Payload)

variable {w X Y : Bi} {n m : Nat} {xs : Fin n → Bi} {ys : Fin m → Bi}

theorem blueMatch (s : Payload w) (b : Has X) (c : Clean Y ∨ Y = unary B w)
    (pure : ∀ j, ¬ Has (ys j))
    (e : Enters (frame (unary B w) (arms X xs)) (frame (unary B w) (arms Y ys))) :
    Enters X Y ∧ Fits xs ys := by
  have lim (i) (h : Enters (unary B w) (arms Y ys i)) : Enters (arms Y ys i) (unary B w) := by
    cases i using Fin.cases with
    | zero =>
      rcases c with clean|rfl
      · exact (clean.avoid s h).elim
      exact EChain.self _
    | succ j => exact (pure j (into (hasRoot _) h)).elim
  have fit := EightGreen.shortMatch s.size lim e
  exact ⟨ShiftOrder.head b pure fit, MixedOrder.cancel
    (ShiftOrder.changeSide b pure fit (EChain.self X))⟩

theorem blueEnter (z : Bi) (e : Enters X Y) (fit : Fits xs ys) :
    Enters (frame z (arms X xs)) (frame z (arms Y ys)) := by
  apply into (frameEnter (MixedOrder.add fit X) z)
  apply frameEnter
  refine ⟨id,Function.injective_id,?_⟩
  intro i
  cases i using Fin.cases with
  | zero => exact e
  | succ j => exact EChain.self _

theorem blueMiss (s : Payload w) (b : Has (graft C xs)) :
    ¬ Enters (graft C xs) (unary B w) := by
  intro e
  rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨_,d⟩
  · contradiction
  exact s.clear (into b d)

theorem blueReflect (e : Enters (pair (leaf B) X) (pair (leaf B) Y)) : Enters X Y :=
  GreensLow.reflect e

#print axioms blueMatch
#print axioms blueEnter
#print axioms blueMiss
#print axioms blueReflect
end TreeThree.NineMix
