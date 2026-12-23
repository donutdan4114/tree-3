import TreeThree.Spare
import TreeThree.Seventh

/-! Codes shared by the two residual colour games after turn seven.
The flag adds a payment to just the single-tag pure forests. -/
namespace TreeThree.Shift
open NativeBranches FundingShapes EJ
open T5 (arms frame forkTop Good)
open DPrelude (green)

def Payload (w : Bi) := w = green 2 ∨ w = forkTop
def Order (p Y : Small.Bi) (w : Bi) :=
  (p = DGoal.F ∧ Y = Fifth.chain5 ∧ w = green 2) ∨ (p = DGoal.L ∧ Y = Fifth.stars5 ∧ w = forkTop)
theorem Order.payload {p Y : Small.Bi} {w : Bi} (r : Order p Y w) : Payload w :=
  r.imp (fun h => h.2.2) (fun h => h.2.2)
theorem Order.row {p Y : Small.Bi} {w : Bi} (r : Order p Y w) : SixClass.Row p Y (unary B w) := by
  rcases r with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact SixClass.chains
  exact SixClass.stars

def Clean (A : Bi) := Good forkTop A ∧ Good (green 2) A

inductive Mark where
  | root
  | plain {n : Nat} (xs : Fin n → Bi) (clear : ∀ i, ¬ Has (xs i))
  | side {n : Nat} (xs : Fin n → Bi) (clear : ∀ i, ¬ Has (xs i))
      (X : Bi) (blue : Has X) (clean : Clean X)
  | twin {n : Nat} (xs : Fin n → Bi) (clear : ∀ i, ¬ Has (xs i))

def shape (w : Bi) (pay : Bool) : Mark → Bi
  | .root => unary B w
  | .plain xs _ => if pay then frame (unary B w) (arms w xs) else frame (unary B w) xs
  | .side xs _ X _ _ => frame (unary B w) (arms X xs)
  | .twin xs _ => frame (unary B w) (arms (unary B w) xs)

variable {w A : Bi}
theorem Payload.size (h : Payload w) : (unary B w).nodes.length = 4 := by
  rcases h with rfl|rfl <;> rfl

theorem Payload.clear (h : Payload w) : ¬ Has w := by
  rcases h with rfl|rfl
  · exact EChain.blue_not_stem _ 2
  intro e
  have t := (NativeBranches.exact ..).mp e
  rw [←Patterns.realize_eq,←Patterns.realize_eq] at t
  exact Bool.false_ne_true ((by decide +kernel : Alphabet.fits (Patterns.realize (leaf B))
    (Patterns.realize forkTop) = false).symm.trans (Alphabet.fits_iff.mpr t))

theorem Clean.avoid (h : Clean A) (p : Payload w) : ¬ Enters (unary B w) A := by
  rcases p with rfl|rfl
  · exact h.2.2.2
  exact h.1.2.2

theorem tag (w : Bi) (b : Bool) (x : Mark) : Enters (unary B w) (shape w b x) := by
  cases x with
  | root => exact EChain.self _
  | plain => simp only [shape]; split <;> exact MixedOrder.main _
  | side | twin => exact MixedOrder.main _

end TreeThree.Shift
