import TreeThree.EightValid

namespace TreeThree.EightGreen
open NativeBranches FundingShapes EJ
open DModel (raw view)
variable {p Y : Small.Bi} {w : Bi}

theorem plainValid (r : Shift.Order p Y w) {n} {xs : Fin n → Bi} (clear : ∀ i, ¬ Has (xs i)) :
    ShiftReplay.Moves p Y w (real (T5.frame (unary B w) xs)) := Eight.plain r xs clear

theorem bare {m : Bi} (c : Shift.Clean m) (ng : ¬ Enters (leaf C) m) : Enters m (leaf B) := by
  have b : Has m := by
    by_contra no
    exact ng (DModel.green no)
  have el := T5Short.eligible T5.chain b c.1
  obtain ⟨e,f⟩ := DModel.original el.1
  have k := MixedShape.noGreen (view (real m)) (fun h => ng (into h ((NativeBranches.exact ..).mpr f)))
  rw [k] at e
  exact (NativeBranches.exact ..).mpr e

#print axioms bare
end TreeThree.EightGreen
