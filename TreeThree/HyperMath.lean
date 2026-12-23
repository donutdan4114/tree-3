import TreeThree.DiagonalNextMargin

/-! Iterate the diagonal construction to arbitrary finite depth.
These statements concern the numerical hierarchy. Realizing a
level inside the tree game also requires an embedding argument. -/
namespace TreeThree.Hyper
open DiagonalNext (Fast Chain)
open SafeGrowth (gain iterMono plus last)
open GoucherRuns (weak)
open BoostNext (gainSteps forward)
open MarkerGrowth (iterate)

def ladder (p : (Nat → Nat) → Nat → Nat) (g : Nat → Nat) : Nat → Nat → Nat
  | 0 => g
  | i+1 => p (ladder p g i)

def op (n : Nat) : Nat → (Nat → Nat) → Nat → Nat
  | 0 => DiagonalNext.more n
  | d+1 => fun g => DiagonalNext.jump n (ladder (op n d) g)

variable {g : Nat → Nat} {n : Nat}

private def Admissible (p : (Nat → Nat) → Nat → Nat) : Prop :=
  ∀ {g}, Fast g → Fast (p g) ∧ ∀ {x}, 20 ≤ x → iterate g 18 x ≤ p g x

private theorem build {p} (h : Admissible p) (s : Fast g) :
    Chain (ladder p g) := by
  have f (i : Nat) : Fast (ladder p g i) := by
    induction i with
    | zero => exact s
    | succ i ih => exact (h ih).1
  exact ⟨f,fun i _ hx => (h (f i)).2 hx⟩

private theorem admissible (lo : 20 ≤ n) (d : Nat) : Admissible (op n d) := by
  induction d with
  | zero =>
    intro g s
    exact ⟨DiagonalNext.rapid s lo,fun hx => DiagonalNext.many s lo (by omega)⟩
  | succ d ih =>
    intro g s
    have c := build ih s
    exact ⟨DiagonalNext.rapidJump c lo,fun hx => DiagonalNext.leap c lo hx⟩

theorem fast (lo : 20 ≤ n) (d : Nat) (s : Fast g) : Fast (op n d g) :=
  (admissible lo d s).1

theorem advances (lo : 20 ≤ n) (d : Nat) (s : Fast g) {x} (hx : 20 ≤ x) :
    iterate g 18 x ≤ op n d g x :=
  (admissible lo d s).2 hx

theorem sound (lo : 20 ≤ n) (d : Nat) (s : Fast g) :
    Chain (ladder (op n d) g) :=
  build (admissible lo d) s

theorem eqRow (n : Nat) (g : Nat → Nat) : ladder (op n 0) g = DiagonalNext.rowFn n g := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih => rw [ladder,ih,DiagonalNext.rowFn]; rfl

theorem eqFamily (n : Nat) : ladder (op n 1) gain = DiagonalNext.family n := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [ladder,ih,DiagonalNext.family]
    change DiagonalNext.jump n (ladder (op n 0) _) = _
    rw [eqRow]

theorem eqSuper (n : Nat) : op n 2 gain = DiagonalNext.super n := by
  change DiagonalNext.jump n (ladder (op n 1) gain) = _
  rw [eqFamily]
  rfl

theorem gainFast : Fast gain := (DiagonalNext.chain (n:=20) (by decide)).1 0

/-- One application of the next diagonal dominates eighteen
applications of the current diagonal. -/
theorem higher (lo : 20 ≤ n) (d : Nat) (s : Fast g) {x} (hx : 20 ≤ x) :
    iterate (op n d g) 18 x ≤ op n (d+1) g x :=
  DiagonalNext.raises (sound lo d s) lo hx

theorem compare (lo : 20 ≤ n) (d : Nat) (s : Fast g) (r : Nat) :
    iterate (op n d g) (18*r) n ≤ iterate (op n (d+1) g) r n := by
  have f := fast lo d s
  induction r with
  | zero => rw [Nat.mul_zero,iterate,iterate]
  | succ r ih =>
    have := gainSteps f.1 lo (18*r)
    rw [Nat.mul_succ,plus,last (op n (d+1) g)]
    exact (iterMono (g:=op n d g) (fun e => f.2 e) 18 ih).trans (higher lo d s (by omega))

theorem superFast (lo : 20 ≤ n) : Fast (DiagonalNext.super n) := by
  rw [←eqSuper]
  exact fast lo 2 gainFast

theorem superOffset {x k : Nat} (lo : 20 ≤ n) (big : 20 ≤ x) (extra : k ≤ x) :
    k+x + weak (k+x) < DiagonalNext.super n x := by
  have cap := DiagonalNext.offset (n:=n) lo big extra
  rw [←DiagonalNext.old] at cap
  have c := DiagonalNext.chain lo
  exact cap.trans_le ((forward (c.1 1).1 big (by decide : 1 ≤ 18)).trans
    (DiagonalNext.raises c lo big))

theorem margin {n k r d : Nat} (lo : 249 ≤ n) (budget : k ≤ 69*r+82)
    (steps : r+2 ≤ 18*(d-1)) :
    let y := k + iterate (DiagonalNext.super n) r n
    y + weak y + 1 < iterate (op n 3 gain) (d-1) n := by
  have large : 20 ≤ n := by omega
  let x := iterate (DiagonalNext.super n) r n
  have size : n+20*(18*(18*r)) ≤ x :=
    (BoostNext.long large (18*r)).trans (DiagonalNext.compare large r)
  have cap := superOffset (n:=n) large (x:=x) (k:=k) (by omega) (by omega)
  have bound := compare large 2 gainFast (d-1)
  rw [eqSuper] at bound
  let z := DiagonalNext.super n x
  have hi : 20 ≤ z := by unfold z; omega
  have m := gainSteps (superFast large).1 hi 1
  change z+20 ≤ DiagonalNext.super n z at m
  have up := (forward (superFast large).1 large steps).trans bound
  rw [show r+2=r+1+1 from rfl,last,last _ r] at up
  change DiagonalNext.super n z ≤ _ at up
  change k+x+weak (k+x)+1 < _
  change k+x+weak (k+x)<z at cap
  exact Nat.lt_of_lt_of_le (by omega) up

#print axioms fast
#print axioms advances
#print axioms sound
#print axioms eqSuper
#print axioms margin
end TreeThree.Hyper
