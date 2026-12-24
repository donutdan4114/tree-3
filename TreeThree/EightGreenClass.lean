import TreeThree.EightGreenCore
import TreeThree.EightGreenStart

/-! Exhaustiveness of the replay cases. If a remaining frame has
three arms beside the tag, the non-green arm cannot itself be a tag. -/
namespace TreeThree.EightGreen
open NativeBranches FundingShapes EJ
open MixedOrder (Fits frameEnter)
open T5 (frame arms)
open EightCover (three two)
open ShiftReplay (Moves)
open Small (E)
open DModel (raw view)

variable {p Y T : Small.Bi} {w z A : Bi} {n : Nat} {xs : Fin n → Bi}

def Remain (p Y : Small.Bi) (w : Bi) (T : Small.Bi) :=
  Moves p Y w T ∧ ¬ E (Eight.choice (unary B w) .ggg) T

theorem few (clear : ∀ i, ¬ Has (xs i)) (ban : ¬ Fits (three (leaf C)) xs) : n ≤ 2 := by
  by_contra! h
  apply ban
  refine ⟨Fin.castLE h,fun _ _ e => Fin.ext (congrArg (Fin.val (n:=n)) e),?_⟩
  intro i
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;>
    exact DModel.green (clear _)

theorem strict (clear : ∀ i, ¬ Has (xs i)) (ban : ¬ Fits (three (leaf C)) (arms A xs))
    (green : Enters (leaf C) A) : n+1 ≤ 2 := by
  by_contra! h
  apply ban
  have le : 3 ≤ n+1 := h
  refine ⟨Fin.castLE le,fun _ _ e => Fin.ext (congrArg (Fin.val (n:=n+1)) e),?_⟩
  intro i
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact green
  · exact DModel.green (clear ⟨0,by omega⟩)
  exact DModel.green (clear ⟨1,by omega⟩)

theorem armLimit (clear : ∀ i, ¬ Has (xs i))
    (lim : Enters (unary B w) A → Enters A (unary B w)) (i) :
    Enters (unary B w) (arms A xs i) → Enters (arms A xs i) (unary B w) := by
  cases i using Fin.cases with
  | zero => exact lim
  | succ j => exact fun e => (noTag clear j e).elim

theorem replace {a b : Bi} (e : Enters a b) (xs : Fin n → Bi) :
    Enters (frame z (arms a xs)) (frame z (arms b xs)) := by
  apply frameEnter
  refine ⟨id,Function.injective_id,?_⟩
  intro i
  cases i using Fin.cases with
  | zero => exact e
  | succ j => exact EChain.self _

theorem classify (r : Shift.Order p Y w) (h : Remain p Y w T) :
    ∃ i : Item w, Same i.before (raw (view T)) := by
  have ban {n : Nat} {xs : Fin n → Bi} (e : Same (frame (unary B w) xs) (raw (view T))) :
      ¬ Fits (three (leaf C)) xs := by
    intro cmp
    have em := (NativeBranches.exact ..).mp (into (frameEnter cmp _) e.1)
    exact h.2 (ProfileTrees.law.trans em (DModel.original h.1.1.1.1.1).2)
  rcases ShiftClass.classify r h.1 with ⟨clear,_⟩|⟨u,e⟩
  · exact ⟨.low _ (DModel.mark h.1.1.1.1.1) clear,EChain.self _,EChain.self _⟩
  cases u with
  | root => exact ⟨.bare,e⟩
  | plain xs clear =>
    exact ⟨.short xs (few clear (ban e)) (fun i cmp => (noTag clear i cmp).elim)
      (fun s => plainValid s clear),e⟩
  | twin xs clear =>
    have g : Enters (leaf C) (unary B w) :=
      (constructorLaw ..).mpr (.inr ⟨0,DModel.green r.payload.clear⟩)
    exact ⟨.short _ (strict clear (ban e) g) (armLimit clear id)
      (fun s => ShiftGood.valid s (.twin xs clear)),e⟩
  | @side n xs clear X blue clean =>
    have le : n ≤ 2 := few clear (fun f => ban e (ShiftOrder.skip f X))
    by_cases eq : n = 2
    · subst n
      have b := bare clean (fun green => (by decide : ¬ 2+1 ≤ 2) (strict clear (ban e) green))
      exact ⟨.triple xs clear,into (replace blue xs) e.1,into e.2 (replace b xs)⟩
    exact ⟨.short (arms X xs) (by omega) (armLimit clear (fun a => (clean.avoid r.payload a).elim))
      (fun s => ShiftGood.valid s (.side xs clear X blue clean)),e⟩

theorem valid (r : Shift.Order p Y w) (i : Item w) : Moves p Y w (real i.after) := by
  cases i with
  | low _ b c => exact ShiftGood.unitLow r c b
  | bare => exact ShiftGood.valid r .root
  | short _ _ _ ok => exact ok r
  | triple _ clear => exact plainValid r (greenArms clear)

end TreeThree.EightGreen
