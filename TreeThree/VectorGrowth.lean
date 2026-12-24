import TreeThree.GraftWidth

/-! The dimension of a vector is the last output of the preceding phase.
At depth zero a full Pair game pays for one application of gain. -/
noncomputable section
namespace TreeThree.VectorGrowth
open MarkerGrowth (iterate)
open GuardTriple (gain)
open GoucherRuns (weak weakGrow)

def level : Nat → Nat → Nat
  | 0, z => gain z
  | d+1, z => iterate (level d) z z

def diag (z : Nat) := level z z
def seed := gain 10
def phases := 281474976710643
def length := iterate gain (weak GuardPrefix.index) (iterate diag phases seed)

theorem advance {g : Nat → Nat} (h : ∀ z, z ≤ g z) (m z : Nat) : z ≤ iterate g m z := by
  induction m generalizing z with
  | zero => exact le_rfl
  | succ m ih => exact (h _).trans (ih _)

theorem grow (d z : Nat) : z ≤ level d z := by
  induction d generalizing z with
  | zero => exact PrefixWidth.grow z
  | succ d ih => exact advance ih z z

theorem diagGrow (z : Nat) : z ≤ diag z := grow _ _

theorem mono (d : Nat) {x y : Nat} (h : x ≤ y) : level d x ≤ level d y := by
  induction d generalizing x y with
  | zero => exact PrefixWidth.mono h
  | succ d ih =>
    rw [level,level]
    apply (SafeGrowth.iterMono ih _ h).trans
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [SafeGrowth.plus]
    exact advance (grow _) _ _

theorem depth {d e z : Nat} (h : d ≤ e) (pos : 1 ≤ z) : level d z ≤ level e z := by
  induction e,h using Nat.le_induction with
  | base => exact le_rfl
  | succ e _ ih =>
    apply ih.trans
    rw [level]
    cases z with
    | zero => contradiction
    | succ n => exact advance (grow e) n _

theorem diagMono {x y : Nat} (h : x ≤ y) : diag x ≤ diag y := by
  rcases h.eq_or_lt with rfl | lt
  · exact le_rfl
  exact (mono x lt.le).trans (depth lt.le (by omega))

/-- Two weak calls at ten already exceed the original number of tags
by at least the five steps needed to cover the old reserve. -/
theorem seedTags : weak GuardPrefix.index + 5 ≤ seed := by
  have q : GuardPrefix.index + 5 ≤ weak 10 := by
    have v : weak 3 ≤ weak 10 := Spine.mono 0 (by decide : 3 ≤ 10)
    rw [WeakExact.value] at v
    unfold GuardPrefix.index
    omega
  have steps (n : Nat) : weak GuardPrefix.index + n ≤ weak (GuardPrefix.index+n) := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (Nat.add_le_add_right ih 1).trans (GuardPrefix.weakStep _)
  have twice : weak (weak 10) ≤ gain 10 :=
    SafeGrowth.iterSteps weakGrow (by have := weakGrow 10; omega : 2 ≤ weak 10 - 1)
  exact ((steps 5).trans (Spine.mono 0 q)).trans twice

theorem seedLarge : 16 ≤ seed := by
  have h := weakGrow GuardPrefix.index
  have m : 16 ≤ GuardPrefix.index := by decide
  have := seedTags
  omega

#print axioms grow
#print axioms diagMono
#print axioms seedTags
#print axioms seedLarge
end TreeThree.VectorGrowth
end
