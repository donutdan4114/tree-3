import TreeThree.UpperShiftReplay
import TreeThree.PureBudget

/-! All four upper calculations can fund the indicated extra moves
immediately after the seventh turn, before the unrestricted game. -/
namespace TreeThree.UpperShift
open Upper ExtraCap
open MarkerGrowth (iterate)
open SafeBound (base)

theorem more : 2 * base + 10 ≤ count := by
  have h := GoucherRuns.iterGrow step rise base 8
  unfold count
  omega

theorem huge : 2^999 ≤ count :=
  PureBudget.reserve.trans (show base ≤ count by have := more; omega)

theorem large : 8 ≤ count := by
  have := more
  omega

theorem room {h k : Nat} (r : ExtraCap.Ready h) (allowed : k ≤ count) :
    8+k+ShiftBounds.value UpperGhost.P UpperGhost.Y (DPrelude.green 2) (8+k) ≤ h := by
  obtain ⟨a,⟨p⟩,bound⟩ := r
  exact (realRoom p (shorten (paid p) allowed)).trans bound

#print axioms more
#print axioms huge
#print axioms room
end TreeThree.UpperShift
