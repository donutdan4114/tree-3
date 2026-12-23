import TreeThree.AfterBandSweep

/-! Six short-counter settings pay for the former score as an input.
The first three build the turn budget. The last three run a copy of the
earlier sweep and two zero-rank countdowns, keeping the enclosing rank
fixed throughout. -/
namespace TreeThree.AfterBand
open TreeResearch GoucherRuns Band
open MarkerGrowth (iterate)
open Spine (N)
open BandTail (M I)

private theorem last (n x : Nat) :
    iterate weak (n+1) x = weak (iterate weak n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih _

/-- Four extra weak steps after the old bottom countdown suffice for
both the prior score and its new quadratic cost. -/
theorem restart : weak prior ≤ iterate weak (I+4) I := by
  let z := iterate weak I I
  have old := BandTail.room
  have high : Band.count ≤ I := by unfold BandTail.prior at old; omega
  have m := BandTail.first
  have big : I+I ≤ z := iterGrow weak weakGrow I I
  have linear := Nat.mul_le_mul_right z (show 6 ≤ z by omega)
  have sq : z*z ≤ weak z := reserve (by omega)
  have large : BandTail.count ≤ weak z := by
    change Band.count + 2*M + 2*I + z ≤ _
    omega
  have next : weak BandTail.count ≤ weak (weak z) := Spine.mono 0 large
  have a := weakGrow (weak z)
  have b := Spine.four (weak (weak z)) (by omega)
  have funded : prior ≤ weak (weak (weak z)) := by unfold prior; omega
  rw [show I+4 = I+1+1+1+1 by omega,last,last,last,last]
  exact Spine.mono 0 funded

variable {d m t n p : Nat}

private abbrev Shell (d m : Nat) := Heads Bottom (d+1) 0 m

private theorem add (fit : 2*d+m+4 ≤ t)
    (first : Play (Stack Bottom (d+1) 0) (t-(2*(d+1)+m+2)) n)
    (rest : Play (Shell d m) (t+n) p) : Play (Shell d (m+1)) t p :=
  (push bottomGood (by omega) first rest).weaken (fun h => h) (Nat.le_add_left _ _)

private theorem layer (d m x t : Nat) (fit : x+4+m+1 ≤ t) :
    Play (Stack Bottom (d+1) 0) t (2*iterate weak (m+1) x) := by
  have h := (BandTail.singles m x t fit).top (Nat.le_refl _)
  exact h.weaken (fun a => belowRank (includeTop a) (by omega)) (Nat.le_refl _)

private theorem copy (d t : Nat) (rank : N ≤ d) (fit : 6*N+8 ≤ t) :
    Play (Stack Bottom (d+1) 0) t (2*Band.sweep N N + 2*M) := by
  have h := BandTail.reserved N N t startSize (Nat.le_refl _) (by omega)
  rw [if_neg (by have := startSize; omega : ¬N=0)] at h
  exact h.weaken (fun a => belowRank a.1.choose_spec (by omega)) (Nat.le_refl _)

noncomputable def rounds (d m : Nat) := iterate (sweep d) (m+1) prior

private theorem countdown (rank : N ≤ d) (depth : d+4 ≤ prior)
    (fit : 2*d+m+31+2*f 6 ≤ t) :
    Play (Shell d (m+3)) t (2*weak (rounds d m)) := by
  have n := startSize
  have a := BandTail.reserveSize
  have b := BandTail.first
  have copied := copy d (t-(2*(d+1)+(m+2)+2)) rank (by unfold N; omega)
  apply add (by omega) copied
  have front : Play (Stack Bottom (d+1) 0)
      (t+(2*Band.sweep N N+2*M)-(2*(d+1)+(m+1)+2)) (2*I) :=
    layer d M Band.count _ (by unfold Band.count; omega)
  apply add (by omega) front
  have tail := layer d (I+3) I (t+(2*Band.sweep N N+2*M)+2*I-(2*(d+1)+m+2))
    (by omega)
  apply add (by omega) tail
  have room := minimum
  have bound : weak prior ≤ iterate weak (I+3+1) I := restart
  exact batch d m prior _ (by unfold N at n; omega) depth (by omega)

/-- The initial turn need only exceed twice the outer rank by m+11.
Even at this tight budget the first two short blocks lift the inner
budget to at least 24, sufficient for the six weak iterations. -/
theorem enclosing (rank : N ≤ d) (depth : d+4 ≤ prior)
    (fit : 2*d+m+13 ≤ t) :
    Play (Shell d (m+6)) t (2*weak (rounds d m)) := by
  have a := weakGrow 0
  have b : 8 ≤ weak 3 := Spine.weakExp 3 (by decide)
  apply add (n:=2*weak 0) (by omega)
  · exact (bottomPlay 0 _ (by omega)).weaken Stack.base (Nat.le_refl _)
  apply add (n:=2*weak 3) (by omega)
  · exact (bottomPlay 3 _ (by omega)).weaken Stack.base (Nat.le_refl _)
  apply add (n:=2*f 6) (by omega)
  · exact layer d 5 7 _ (by omega)
  exact countdown rank depth (by omega)

theorem finish (rank : N ≤ d) (depth : d+4 ≤ prior)
    (fit : 2*d+m+13 ≤ t) :
    Play Line t (2*weak (rounds d m) + 2*weak (sweep d (rounds d m))) := by
  have big := minimum
  have size := startSize
  have lo : 9 ≤ prior := by unfold N at size; omega
  have more : prior ≤ rounds d m := sweepMany _ _ _ (by omega)
  exact release _ _ _ _ (by omega) (by omega) (enclosing rank depth fit)

#print axioms restart
#print axioms enclosing
#print axioms finish
end TreeThree.AfterBand
