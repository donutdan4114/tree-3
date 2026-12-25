import TreeThree.VectorWidth

/-! Iterate the vector construction on functions, taking the current
input as both the number of levels and the dimension at a new level. -/
noncomputable section
namespace TreeThree.NestGrowth
open MarkerGrowth (iterate)
open GuardTriple (gain)
open VectorGrowth (diag seed phases)

def vec (g : Nat → Nat) : Nat → Nat → Nat
  | 0, z => g z
  | d+1, z => iterate (vec g d) z z

def H : Nat → Nat → Nat
  | 0, z => gain z
  | i+1, z => vec (H i) z z

def phi (z : Nat) := H z z

theorem vecGrow {g : Nat → Nat} (inc : ∀ u, u ≤ g u) (d z : Nat) : z ≤ vec g d z := by
  induction d generalizing z with
  | zero => exact inc z
  | succ d ih => exact VectorGrowth.advance ih z z

theorem grow (i z : Nat) : z ≤ H i z := by
  induction i generalizing z with
  | zero => exact PrefixWidth.grow z
  | succ i ih => exact vecGrow ih z z

theorem rise (z : Nat) : z ≤ phi z := grow z z

theorem vecMono {g : Nat → Nat} (inc : ∀ u, u ≤ g u) (m : Monotone g)
    (d : Nat) : Monotone (vec g d) := by
  induction d with
  | zero => exact m
  | succ d ih =>
    intro x y e
    rw [vec,vec]
    apply (SafeGrowth.iterMono (fun h => ih h) _ e).trans
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le e
    rw [SafeGrowth.plus]
    exact VectorGrowth.advance (vecGrow inc d) r _

theorem vecDepth {g : Nat → Nat} (inc : ∀ u, u ≤ g u) {d e z : Nat}
    (le : d ≤ e) (pos : 1 ≤ z) : vec g d z ≤ vec g e z := by
  induction e,le using Nat.le_induction with
  | base => exact le_rfl
  | succ e _ ih =>
    apply ih.trans
    rw [vec]
    cases z with
    | zero => contradiction
    | succ u => exact VectorGrowth.advance (vecGrow inc e) u _

theorem hMono (i : Nat) : Monotone (H i) := by
  induction i with
  | zero => exact fun _ _ e => PrefixWidth.mono e
  | succ i ih =>
    intro x y e
    rcases e.eq_or_lt with rfl|lt
    · exact le_rfl
    rw [H,H]
    exact (vecMono (grow i) ih x lt.le).trans (vecDepth (grow i) lt.le (by omega))

theorem hDepth {i j z : Nat} (le : i ≤ j) (pos : 1 ≤ z) : H i z ≤ H j z := by
  induction j,le using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [H]
    exact ih.trans (vecDepth (grow j) (Nat.zero_le z) pos)

theorem mono {x y : Nat} (e : x ≤ y) : phi x ≤ phi y := by
  rcases e.eq_or_lt with rfl|lt
  · exact le_rfl
  exact (hMono x lt.le).trans (hDepth lt.le (by omega))

theorem first : H 1 = diag := by
  have same (d : Nat) : vec gain d = VectorGrowth.level d := by
    induction d with
    | zero => rfl
    | succ d ih =>
      funext z
      rw [vec,VectorGrowth.level,ih]
  funext z
  change vec gain z z = VectorGrowth.level z z
  rw [same]

theorem covers {z : Nat} (big : 2 ≤ z) : iterate diag z z ≤ phi z := by
  have pos : 1 ≤ z := by omega
  apply le_trans _ (hDepth big pos)
  rw [show 2=1+1 by rfl,H,first]
  exact vecDepth VectorGrowth.diagGrow (show 1 ≤ z from pos) pos

#print axioms vecGrow
#print axioms grow
#print axioms rise
#print axioms vecMono
#print axioms vecDepth
#print axioms hMono
#print axioms hDepth
#print axioms mono
#print axioms first
#print axioms covers
end TreeThree.NestGrowth
end
