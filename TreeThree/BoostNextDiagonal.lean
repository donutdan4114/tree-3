import TreeThree.BoostNextDiag

/-! A single diagonal replay needs 29 extra vertices. -/
namespace TreeThree.BoostNext
open SafeGrowth (Low last)
open DGoal (Safe)
open GlobalExchange
open MarkerGrowth (iterate)

variable {n m t : Nat}

theorem diagonal (lo : 20 ≤ n) (base : n ≤ peak 8 Low)
    (pos : 0 < m) (has : m ≤ peak t Safe) : jump n m ≤ peak (t+29) Safe := by
  have scheme : Scheme Safe Clear topBox 15 (fun x => 8+2*cost x) (diag n) := by
    refine ⟨topFee,topGood,topOrder,?_⟩
    intro x
    have enough := paid lo base x
    unfold cost at enough ⊢
    omega
  have cap := scheme.step (diagUp lo) pos has
  rw [show t+15+(8+2*cost 0)=t+29 by unfold cost; omega] at cap
  exact cap

theorem long (lo : 20 ≤ n) (d : Nat) : n + 20*(18*d) ≤ iterate (jump n) d n := by
  have c := compare lo d
  rw [← one] at c
  exact (gainSteps (sound lo 1).1 lo _).trans c

theorem global (lo : 20 ≤ n) (base : n ≤ peak 8 Low) (d : Nat) :
    iterate (jump n) d n ≤ peak (8+29*d) Safe := by
  induction d with
  | zero => simpa [iterate] using SafeGrowth.start base
  | succ d ih =>
    rw [last,Nat.mul_succ,←Nat.add_assoc]
    have hi := long lo d
    exact diagonal lo base (by omega) ih

#print axioms diagonal
#print axioms global
end TreeThree.BoostNext
