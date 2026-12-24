import TreeThree.EightValid

/-! Replay after the three-green-leaf eighth move. A frame with three
side arms can only have two green arms and one bare blue arm. Recolour
that blue leaf green. A shorter source using the recoloured leaf may
move to an unused green arm instead. -/
namespace TreeThree.EightGreen
open NativeBranches FundingShapes EJ
open T5 (arms frame)
open MixedOrder (Fits main frameEnter larger frameMatch)
open Shift (Payload Clean)
open ShiftReplay (Moves)
open EightCover (three two)

inductive Item (w : Bi) where
  | low (A : Bi) (blue : Has A) (clean : Clean A)
  | bare
  | short {n : Nat} (xs : Fin n → Bi) (le : n ≤ 2)
      (limit : ∀ i, Enters (unary B w) (xs i) → Enters (xs i) (unary B w))
      (valid : ∀ {p Y}, Shift.Order p Y w → Moves p Y w (real (frame (unary B w) xs)))
  | triple (xs : Fin 2 → Bi) (clear : ∀ i, ¬ Has (xs i))

variable {w X Y z : Bi} {n m : Nat} {xs : Fin n → Bi} {ys : Fin m → Bi}

def Item.before : Item w → Bi
  | .low X _ _ => X
  | .bare => unary B w
  | .short xs _ _ _ => frame (unary B w) xs
  | .triple xs _ => frame (unary B w) (arms (leaf B) xs)

def Item.after : Item w → Bi
  | .low X _ _ => unary C X
  | .bare => unary B w
  | .short xs _ _ _ => frame (unary B w) xs
  | .triple xs _ => frame (unary B w) (arms (leaf C) xs)

theorem fee (p : Payload w) (i : Item w) :
    i.after.nodes.length ≤ i.before.nodes.length + 1 := by
  cases i with
  | low => rw [Item.before,Item.after,T5.unarySize]
  | bare | short => exact Nat.le_succ _
  | triple xs =>
    rw [Item.after,Item.before,T5.frameSize p.size,T5.frameSize p.size]
    have eq : (fun i => (arms (leaf C) xs i).nodes.length) =
        (fun i => (arms (leaf B) xs i).nodes.length) := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [eq]
    exact Nat.le_succ _

theorem shortMatch (sz : z.nodes.length = 4) (lim : ∀ i, Enters z (ys i) → Enters (ys i) z)
    (e : Enters (frame z xs) (frame z ys)) : Fits xs ys := by
  rcases (constructorLaw ..).mp e with ⟨_,f,inj,sub⟩|⟨i,dive⟩
  · exact MixedOrder.cancel (z:=z) ⟨f,fun {_ _} => inj _ _,sub⟩
  cases i using Fin.cases with
  | zero => exact (larger sz _ dive).elim
  | succ j => exact (larger sz _ (into dive (lim j (into (main _) dive)))).elim

theorem greenArms (clear : ∀ j, ¬ Has (ys j)) (i) : ¬ Has (arms (leaf C) ys i) := by
  cases i using Fin.cases with
  | zero => exact EJ.noGreen
  | succ j => exact clear j

theorem noTag (clear : ∀ j, ¬ Has (ys j)) (j) : ¬ Enters (unary B w) (ys j) :=
  fun e => clear j (into (hasRoot _) e)

theorem drop (le : n ≤ m) (clear : ∀ j, ¬ Has (ys j))
    (h : Fits xs (arms (leaf C) ys)) : Fits xs ys := by
  obtain ⟨f,inj,sub⟩ := h
  obtain ⟨k,no⟩ : ∃ k, ∀ i, f i ≠ k := by
    by_contra! bad
    choose g rev using bad
    apply Nat.not_succ_le_self m
    exact (NativeChildren.finiteInjection g (fun i j eq =>
      (rev i).symm.trans ((congrArg f eq).trans (rev j)))).trans le
  let g := Equiv.swap 0 k
  have moved (i) : ∃ j : Fin m, g (f i) = j.succ := by
    cases eq : g (f i) using Fin.cases with
    | zero =>
      have fixed : g k = 0 := Equiv.swap_apply_right _ _
      exact (no i (g.injective (eq.trans fixed.symm))).elim
    | succ j => exact ⟨j,rfl⟩
  refine ⟨fun i => (moved i).choose,?_,?_⟩
  · intro i j eq
    exact inj (g.injective ((moved i).choose_spec.trans
      ((congrArg Fin.succ eq).trans (moved j).choose_spec.symm)))
  intro i
  have t := sub i
  by_cases eq : f i = 0
  · rw [eq] at t
    exact into t (DModel.green (clear _))
  have back : f i = (moved i).choose.succ := by
    simpa only [g,Equiv.swap_apply_of_ne_of_ne eq (no i)] using (moved i).choose_spec
  rw [back] at t
  exact t

theorem toTag (blue : Has X) (clear : ∀ j, ¬ Has (ys j))
    (e : Enters (unary C X) (frame z ys)) : Enters X z := by
  have one : ∃ i, Enters X (arms z ys i) := by
    rcases (constructorLaw ..).mp e with ⟨_,f,_,sub⟩|⟨i,dive⟩
    · exact ⟨f 0,sub 0⟩
    exact ⟨i,into (SevenArms.up _) dive⟩
  obtain ⟨i,h⟩ := one
  cases i using Fin.cases with
  | zero => exact h
  | succ j => exact (clear j (into blue h)).elim

theorem reflect (p : Payload w) {i j : Item w} (cmp : Enters i.after j.after) :
    Enters i.before j.before := by
  cases i with
  | low X blue =>
    cases j with
    | low => exact GreensOrder.cancelUnary cmp
    | bare | short => exact into (SevenArms.up X) cmp
    | triple ys clear =>
      exact into (toTag blue (greenArms clear) cmp) (main _)
  | bare =>
    cases j with
    | low _ _ c => exact ((ShiftGood.unitClean c).avoid p cmp).elim
    | bare | short => exact cmp
    | triple => exact main _
  | short xs le =>
    cases j with
    | low _ _ c => exact ((ShiftGood.unitClean c).avoid p (into (main _) cmp)).elim
    | bare | short => exact cmp
    | triple ys clear =>
      have f := frameMatch p.size (noTag (greenArms clear)) cmp
      exact frameEnter (ShiftOrder.skip (drop le clear f) _) _
  | triple xs =>
    cases j with
    | low _ _ c => exact ((ShiftGood.unitClean c).avoid p (into (main _) cmp)).elim
    | bare => exact (larger p.size _ cmp).elim
    | short ys le lim =>
      have : 3 ≤ 2 := (shortMatch p.size lim cmp).le.trans le
      contradiction
    | triple ys clear =>
      have f := frameMatch p.size (noTag (greenArms clear)) cmp
      exact frameEnter (MixedOrder.add (MixedOrder.cancel f) _) _

end TreeThree.EightGreen
