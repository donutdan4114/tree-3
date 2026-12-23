import TreeThree.SegmentGrowth

/-!
The first two diagonalizations suffice to pass the complete spine bound,
including its final weak-tree history.
-/
namespace TreeThree.Segment
open GoucherRuns
open MarkerGrowth (iterate)

private theorem advance {g : Nat → Nat} (gain : ∀ x, x ≤ g x) (k x : Nat) :
    x ≤ iterate g k x := by
  induction k generalizing x with
  | zero => exact Nat.le_refl _
  | succ k ih => exact (gain x).trans (ih (g x))

private theorem more {g : Nat → Nat} (gain : ∀ x, x ≤ g x) {k l : Nat}
    (h : k ≤ l) (x : Nat) : iterate g k x ≤ iterate g l x := by
  induction k generalizing l x with
  | zero => exact advance gain l x
  | succ k ih =>
    cases l with
    | zero => contradiction
    | succ l => exact ih (Nat.le_of_succ_le_succ h) (g x)

private theorem liftGain {g : Nat → Nat} (gain : ∀ x, x ≤ g x) (k x : Nat) :
    x ≤ liftRule g k x := by
  induction k generalizing x with
  | zero => exact gain x
  | succ k ih => exact advance ih x x

private theorem liftLevel {g : Nat → Nat} (gain : ∀ x, x ≤ g x) {k l x : Nat}
    (h : k ≤ l) (hx : 1 ≤ x) : liftRule g k x ≤ liftRule g l x := by
  induction l with
  | zero => rw [Nat.eq_zero_of_le_zero h]
  | succ l ih =>
    rcases Nat.lt_or_eq_of_le h with lt|rfl
    · exact (ih (Nat.le_of_lt_succ lt)).trans (more (liftGain gain l) hx x)
    · exact Nat.le_refl _

private theorem gainF (r x : Nat) : x ≤ F r x := by
  induction r generalizing x with
  | zero => exact (weakGrow x).le
  | succ r ih => exact liftGain ih x x

theorem G_ge (r k x : Nat) (hx : 1 ≤ x) : F r x ≤ G r k x :=
  liftLevel (gainF r) (Nat.zero_le k) hx

private theorem FLevel {r s x : Nat} (h : r ≤ s) (hx : 1 ≤ x) : F r x ≤ F s x := by
  induction s with
  | zero => rw [Nat.eq_zero_of_le_zero h]
  | succ s ih =>
    rcases Nat.lt_or_eq_of_le h with lt|rfl
    · exact (ih (Nat.le_of_lt_succ lt)).trans (G_ge s x x hx)
    · exact Nat.le_refl _

theorem F_ge (r x : Nat) (hx : 1 ≤ x) : x ≤ F r x :=
  (weakGrow x).le.trans (FLevel (Nat.zero_le r) hx)

open Spine (D H N rounds count)

private theorem first : F 1 = H := by
  have eq (k : Nat) : liftRule weak k = D k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      funext x
      rw [liftRule,ih,D]
  funext x
  exact congrFun (eq x) x

private noncomputable def E := liftRule H 1

private theorem Hgain (x : Nat) : x ≤ H x := Spine.grows x x

private theorem Ege (x : Nat) : x ≤ E x := liftGain Hgain 1 x

private theorem Eweak {x : Nat} (hx : 1 ≤ x) : weak x ≤ E x :=
  (Spine.level (Nat.zero_le x) hx).trans (more Hgain hx x)

private theorem twice {x : Nat} (hx : 1 ≤ x) : x+x ≤ E x := by
  have d : x+x ≤ D 1 x := iterGrow weak weakGrow x x
  exact d.trans ((Spine.level hx hx).trans (more Hgain hx x))

private theorem append (g : Nat → Nat) (k l x : Nat) :
    iterate g (k+l) x = iterate g l (iterate g k x) := by
  induction k generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih =>
    rw [Nat.succ_add]
    exact ih (g x)

private theorem twoRounds (lo : 1 ≤ N) : rounds ≤ E (E N) := by
  have enough : 2 ≤ E N := by have := twice lo; omega
  unfold rounds
  rw [append]
  exact more Hgain enough (E N)

/-- Six applications of E cover the coloured history. The next two
pay for its weak tail and the strict inequality. -/
private theorem eight (lo : 8 ≤ N) : count + weak count < iterate E 8 N := by
  have start : N ≤ rounds := advance Hgain (N+2) N
  have upper : f 6 ≤ 6*N+5 := by unfold N; omega
  have price : count ≤ 12*rounds := by unfold count; omega
  have two := twoRounds (by omega)
  have a := twice (x:=E (E N)) (by omega)
  have b := twice (x:=E (E (E N))) (by omega)
  have c := twice (x:=E (E (E (E N)))) (by omega)
  have d := twice (x:=E (E (E (E (E N))))) (by omega)
  have main : count ≤ iterate E 6 N := by
    simp only [iterate]
    omega
  have w : weak count ≤ weak (iterate E 6 N) := Spine.mono 0 main
  have p := advance Ege 6 N
  have tail : weak count ≤ E (iterate E 6 N) := w.trans (Eweak (by omega))
  have strict := weakGrow count
  have last := twice (x:=E (iterate E 6 N)) (by omega)
  change count + weak count < E (E (iterate E 6 N))
  omega

theorem beatsSpine : Spine.count + weak Spine.count < F Spine.N Spine.N := by
  have lo : 8 ≤ N := (weakGrow 8).le.trans Spine.seed
  apply Nat.lt_of_lt_of_le _ (FLevel (r:=2) (by omega) (by omega))
  rw [F,first]
  exact ((eight lo).trans_le (more Ege lo N)).trans_le
    (liftLevel Hgain (show 2 ≤ N by omega) (by omega))

#print axioms F_ge
#print axioms G_ge
#print axioms beatsSpine
end TreeThree.Segment
