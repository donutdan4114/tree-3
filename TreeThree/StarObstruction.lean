import TreeThree.StarForms
import NativeKruskal

/-! A uniform comparison-reflecting code cannot keep avoiding one
member of its own domain. All finite iterations remain in the class,
so the obstruction holds even with unrestricted size overhead. -/
namespace TreeThree.StarObstruction
open TreeResearch
open ProfileTrees (E)
open RayShape (bush bushSize chain chainSize)
open StarForms (Elong)

theorem returns {α : Type} {R : α → α → Prop} (good : MinimalBad.Good R)
    {P : α → Prop} {x : α} (seed : P x) (f : α → α)
    (closed : ∀ a, P a → P (f a))
    (reflect : ∀ a b, P a → P b → R (f a) (f b) → R a b) :
    ∃ a, P a ∧ R x (f a) := by
  by_contra miss
  let seq (i : Nat) := f^[i] x
  have step (i : Nat) : seq (i+1) = f (seq i) := Function.iterate_succ_apply' f i x
  have valid (i : Nat) : P (seq i) := by
    induction i with
    | zero => exact seed
    | succ i ih => rw [step]; exact closed _ ih
  apply good seq
  intro i j lt h
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      rw [step] at h
      exact miss ⟨_,valid j,h⟩
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [step,step] at h
      exact ih j (by omega) (reflect _ _ (valid i) (valid j) h)

def Domain (d : Nat) (T : Tree 1) := E (bush d) T ∧ ¬ E (Elong d) T

theorem seed {d : Nat} (hd : 2 ≤ d) : Domain d (bush (d+1)) := by
  refine ⟨StarWarm.more (by omega),?_⟩
  intro e
  have reverse := TrioNext.reverse e (by rw [StarForms.elongatedSize hd,bushSize,bushSize]; omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  exact StarWarm.noLarger (k:=k) (U:=chain 1)
    (StarWarm.smallNo (by rw [chainSize]; omega)) reverse

theorem obstruction {d : Nat} (hd : 2 ≤ d) (f : Tree 1 → Tree 1)
    (closed : ∀ a, Domain d a → Domain d (f a))
    (reflect : ∀ a b, Domain d a → Domain d b → E (f a) (f b) → E a b) :
    ∃ a, Domain d a ∧ E (bush (d+1)) (f a) :=
  returns (StandardTree.friedmanKruskal 1) (seed hd) f closed reflect

#print axioms returns
#print axioms seed
#print axioms obstruction
end TreeThree.StarObstruction
