import TreeThree.BandTail

/-! Instead of two occurrences at each rank, use a number of occurrences
depending on the latest input. One extra occurrence pays for the next rank. -/
namespace TreeThree.AfterBand
open GoucherRuns Band
open MarkerGrowth (iterate)
open Spine (N)

noncomputable def prior := BandTail.count + weak BandTail.count

/-- The sweep applies each diagonal operation once, in descending order. -/
noncomputable def sweep : Nat → Nat → Nat
  | 0,x => op 1 weak x
  | d+1,x => sweep d (op (d+2) weak x)

private def Fast (g : Nat → Nat) := ∀ x, 2 ≤ x → weak x ≤ g x

private theorem base : Fast weak := fun _ _ => Nat.le_refl _

private theorem gain {g : Nat → Nat} (hg : Fast g) (x : Nat) (lo : 2 ≤ x) :
    x ≤ g x := (weakGrow x).le.trans (hg x lo)

private theorem sameInput {d : Nat}
    (step : ∀ {g}, Fast g → ∀ x, 2 ≤ x → weak (g x) ≤ op d g x)
    {g : Nat → Nat} (hg : Fast g) (x : Nat) (lo : 2 ≤ x) {a b : Nat} (ab : a ≤ b) :
    times (op d) g a x ≤ times (op d) g b x := by
  have raises {f : Nat → Nat} (hf : Fast f) : Fast (op d f) :=
    fun y hy => (hf y hy).trans ((weakGrow _).le.trans (step hf y hy))
  have ok (n : Nat) : Fast (times (op d) g n) := by
    induction n with
    | zero => exact hg
    | succ n ih => exact raises ih
  induction b with
  | zero =>
    rw [Nat.eq_zero_of_le_zero ab]
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le ab with lt|rfl
    · exact (ih (Nat.le_of_lt_succ lt)).trans
        ((weakGrow _).le.trans (step (ok b) x lo))
    · exact Nat.le_refl _

/-- A single additional occurrence pays at least one full weak-tree game
on the previous value. This holds at every rank. -/
private theorem step (d : Nat) {g : Nat → Nat} (hg : Fast g) (x : Nat) (lo : 2 ≤ x) :
    weak (g x) ≤ op d g x := by
  induction d generalizing g x with
  | zero =>
    have later (n y : Nat) (hy : 2 ≤ y) : y ≤ iterate g n y := by
      induction n generalizing y with
      | zero => exact Nat.le_refl _
      | succ n ih => exact (gain hg y hy).trans (ih (g y) (hy.trans (gain hg y hy)))
    obtain ⟨n,e⟩ : ∃ n, x=n+2 := ⟨x-2,by omega⟩
    have big := lo.trans (gain hg x lo)
    change _ ≤ iterate g x x
    conv => rhs; arg 2; rw [e]
    exact (hg (g x) big).trans (later n _ (big.trans (gain hg _ big)))
  | succ d ih =>
    exact (ih hg x lo).trans (sameInput (d:=d) ih hg x lo (a:=1) (b:=x) (by omega))

theorem diagonal (d x : Nat) (lo : 2 ≤ x) :
    twiceRank d x ≤ op (d+1) weak x :=
  sameInput (d:=d) (step d) base x lo (a:=2) lo

theorem diagonalGain (d x : Nat) (lo : 2 ≤ x) :
    x ≤ op (d+1) weak x :=
  (stepRise d x (by omega)).trans (diagonal d x lo)

theorem extra (d x : Nat) (lo : 2 ≤ x) :
    weak (op (d+1) weak x) ≤ times (op d) weak (x+1) x := by
  have ok (n : Nat) : Fast (times (op d) weak n) := by
    induction n with
    | zero => exact base
    | succ n ih =>
      intro y hy
      exact (ih y hy).trans ((weakGrow _).le.trans (step d ih y hy))
  exact step d (ok x) x lo

theorem sweepFirst (d x : Nat) (lo : 2 ≤ x) :
    op (d+1) weak x ≤ sweep d x := by
  induction d generalizing x with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have big := lo.trans (diagonalGain (d+1) x lo)
    exact (diagonalGain d _ big).trans (ih _ big)

theorem sweepGain (d x : Nat) (lo : 2 ≤ x) : x ≤ sweep d x :=
  (diagonalGain d x lo).trans (sweepFirst d x lo)

theorem sweepMany (d n x : Nat) (lo : 2 ≤ x) :
    x ≤ iterate (sweep d) n x := by
  induction n generalizing x with
  | zero => exact Nat.le_refl _
  | succ n ih => exact (sweepGain d x lo).trans (ih _ (lo.trans (sweepGain d x lo)))

theorem minimum : 7 + f 6 ≤ prior := by
  have a := BandTail.extra
  unfold prior
  unfold Band.count at a
  omega

/-- Each complete sweep dominates as many iterations of the operation
at its highest rank as there are units in the input. -/
theorem repeated (d x : Nat) (lo : 2 ≤ x) : iterate (op d weak) x x ≤ sweep d x :=
  (repeatLe (by omega : 1 ≤ x) (Nat.le_refl _)).trans
    ((diagonal d x lo).trans (sweepFirst d x lo))

#print axioms extra
#print axioms repeated
end TreeThree.AfterBand
