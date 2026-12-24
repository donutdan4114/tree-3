import TreeThree.NineQuadFront

/-! Reflection for the four leaf alternative, including comparisons
between the small pure forests and the encoded twin. -/
namespace TreeThree.NineQuad
open NativeBranches FundingShapes EJ
open T5 (frame arms)
open MixedOrder (Fits frameEnter frameMatch main larger)
open Shift (Payload)
open EightGreen (toTag)

variable {w z : Bi} {n m : Nat} {xs : Fin n → Bi} {ys : Fin m → Bi}

theorem noLong {ts : Fin 3 → Bi} (c : ∀ i, ¬ Has (ts i)) :
    ¬ Fits (triple ts) (quad ys) := by
  rintro ⟨f,inj,sub⟩
  have leafAt (i) (ne : f i ≠ 0) : Enters (triple ts i) (leaf C) := by
    have h := sub i
    cases eq : f i using Fin.cases with
    | zero => exact (ne eq).elim
    | succ j => rw [eq] at h; exact h
  by_cases zero : f 0 = 0
  · exact absurd (tripleLeaf c
      (leafAt 1 (fun e => absurd (inj (e.trans zero.symm)) (by decide)))
      (leafAt 2 (fun e => absurd (inj (e.trans zero.symm)) (by decide)))) (by decide)
  have eq (i : Fin 3) (ne : i ≠ 0) : f i = 0 := by
    by_contra bad
    exact ne (tripleLeaf c (leafAt i bad) (leafAt 0 zero))
  exact absurd (inj ((eq 1 (by decide)).trans (eq 2 (by decide)).symm)) (by decide)

theorem liftIn (z : Bi) (xs : Fin n → Bi) : Enters (frame z xs) (frame z (lift xs)) :=
  frameEnter ⟨id,Function.injective_id,fun i => SevenArms.up (xs i)⟩ _

theorem reflect (s : Payload w) {i j : Form w} (cmp : Enters i.out j.out) :
    Enters i.old j.old := by
  cases i with
  | low A b c =>
    cases j with
    | low => exact GreensOrder.cancelUnary cmp
    | root | side => exact into (SevenArms.up A) cmp
    | short xs d => exact into (toTag b (liftPure d) cmp) (main _)
    | long xs d => exact into (toTag b (tripleClear d) cmp) (main _)
    | twin xs d => exact into (toTag b (quadPure d) cmp) (main _)
  | root =>
    cases j with
    | low A _ c => exact ((ShiftGood.unitClean c).avoid s cmp).elim
    | root => exact cmp
    | short | long | side | twin => exact main _
  | short xs c le =>
    cases j with
    | low _ _ d => exact ((ShiftGood.unitClean d).avoid s (into (main _) cmp)).elim
    | root => exact (larger s.size _ cmp).elim
    | short ys d =>
      exact frameEnter (compress (frameMatch s.size (free s (liftPure d)) cmp)) _
    | long ys d =>
      obtain ⟨f,inj,sub⟩ := frameMatch s.size (free s (tripleClear d)) cmp
      exact frameEnter ⟨f,inj,fun i => tripleOne d _ (sub i)⟩ _
    | side => exact into (liftIn _ xs) cmp
    | twin ys d =>
      have fit := frameMatch s.size (free s (quadPure d)) cmp
      exact frameEnter (ShiftOrder.skip (enterQuad fit) _) _
  | long xs c =>
    cases j with
    | low _ _ d => exact ((ShiftGood.unitClean d).avoid s (into (main _) cmp)).elim
    | root => exact (larger s.size _ cmp).elim
    | short ys d le =>
      have : 3 ≤ 2 := (frameMatch s.size (free s (liftPure d)) cmp).le.trans le
      contradiction
    | long ys d =>
      exact frameEnter (tripleOrder c d (frameMatch s.size (free s (tripleClear d)) cmp)) _
    | side ys d le _ _ good =>
      have := (frameMatch s.size (sideFree s d good) cmp).le
      omega
    | twin ys d =>
      exact (noLong c (frameMatch s.size (free s (quadPure d)) cmp)).elim
  | side xs c le X b ok =>
    cases j with
    | low _ _ d => exact ((ShiftGood.unitClean d).avoid s (into (main _) cmp)).elim
    | root | side => exact cmp
    | short ys d => exact (EightChain.blueNotPure s b (liftPure d) cmp).elim
    | long ys d => exact (EightChain.blueNotPure s b (tripleClear d) cmp).elim
    | twin ys d => exact (EightChain.blueNotPure s b (quadPure d) cmp).elim
  | twin xs c le =>
    cases j with
    | low _ _ d => exact ((ShiftGood.unitClean d).avoid s (into (main _) cmp)).elim
    | root => exact (larger s.size _ cmp).elim
    | short ys d k =>
      have : 4 ≤ 2 := (frameMatch s.size (free s (liftPure d)) cmp).le.trans k
      contradiction
    | long ys d =>
      have : 4 ≤ 3 := (frameMatch s.size (free s (tripleClear d)) cmp).le
      contradiction
    | side ys d k _ _ good =>
      have := (frameMatch s.size (sideFree s d good) cmp).le
      omega
    | twin ys d =>
      have fit := frameMatch s.size (free s (quadPure d)) cmp
      exact frameEnter (MixedOrder.add (quadOrder fit le) _) _

#print axioms reflect
end TreeThree.NineQuad
