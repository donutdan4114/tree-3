import proofs.Basic

namespace DecimalExchange
open TreeResearch

/-- Replaying the actual outside subsequence at the first hit. Arbitrary
    initial affordability is needed only for those outsiders. -/
theorem outsidePlay {α : Type} (R : α → α → Prop) (cost : α → Nat)
    (inside : α → Bool) {xs : List α} {old w : Nat}
    (h : Legal R cost old xs)
    (fits : ∀ x ∈ xs, inside x = false → cost x ≤ w) :
    Legal R cost w (xs.filter (fun x => !(inside x))) := by
  induction xs generalizing old w with
  | nil => trivial
  | cons x xs ih =>
    have tail := h.2.2
    by_cases take : inside x=false
    · simp only [List.filter_cons,Bool.not_eq_true',take,if_true]
      refine ⟨fits x (List.mem_cons_self ..) take,?_,?_⟩
      · intro y hy
        exact h.2.1 y (List.mem_filter.mp hy).1
      · exact ih tail (fun y hy e => Nat.le_trans (fits y (List.mem_cons_of_mem _ hy) e) (by omega))
    · have yes : inside x=true := by cases a:inside x <;> simp_all
      simp [yes]
      exact ih tail (fun y hy e => fits y (List.mem_cons_of_mem _ hy) e)

/-- Every kept move is delayed enough when all outsiders move first. -/
theorem insidePlay {α : Type} (R : α → α → Prop) (cost : α → Nat)
    (inside : α → Bool) {xs : List α} {j : Nat} (h : Legal R cost j xs) :
    Legal R cost (j+(xs.filter fun x => !(inside x)).length) (xs.filter inside) := by
  induction xs generalizing j with
  | nil => trivial
  | cons x xs ih =>
    cases e : inside x with
    | false =>
      simp only [List.filter_cons,e,Bool.not_false,if_true,Bool.false_eq_true,if_false,List.length_cons]
      have v := ih h.2.2
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using v
    | true =>
      simp [e]
      refine ⟨Nat.le_trans h.1 (by omega),?_,?_⟩
      · intro z hz
        exact h.2.1 z (List.mem_filter.mp hz).1
      · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih h.2.2

theorem join {α : Type} {R : α → α → Prop} {cost : α → Nat} {xs ys : List α}
    {j : Nat} (a : Legal R cost j xs) (b : Legal R cost (j+xs.length) ys)
    (cross : ∀ x∈xs, ∀ y∈ys, ¬R x y) : Legal R cost j (xs++ys) := by
  induction xs generalizing j with
  | nil => simpa using b
  | cons x xs ih =>
    refine ⟨a.1,?_,?_⟩
    · intro z hz
      exact (List.mem_append.mp hz).elim (a.2.1 z) (cross x (by simp) z)
    · apply ih a.2.2
      · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using b
      · exact fun y hy => cross y (List.mem_cons_of_mem _ hy)

theorem moveOutsidersFirst {α : Type} {R : α → α → Prop} {cost : α → Nat}
    (inside : α → Bool) (ideal : ∀ x y, R x y → inside y=true → inside x=true)
    {j : Nat} {xs : List α} (h : Legal R cost j xs)
    (fits : ∀ x ∈ xs, inside x=false → cost x≤j) :
    let ys := (xs.filter fun x => !(inside x)) ++ xs.filter inside
    Legal R cost j ys ∧ ys.length=xs.length := by
  dsimp only
  constructor
  · apply join (outsidePlay _ _ inside h fits) (insidePlay _ _ inside h)
    intro x hx y hy rel
    have a := (List.mem_filter.mp hx).2
    have b := (List.mem_filter.mp hy).2
    simp [ideal x y rel b] at a
  · clear fits h
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      -- Length is independent of the play and of its starting turn.
      simp only [List.length_append,List.filter_cons,List.length_cons] at *
      cases e : inside x <;> simp [e] at * <;> omega

theorem additiveReplay {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
    {f : α → β} {a : α → Nat} {b : β → Nat} {c w : Nat}
    (reflect : ∀ x y, S (f x) (f y) → R x y)
    (cost : ∀ x, b (f x) ≤ a x+c) {xs : List α} (h : Legal R a w xs) :
    Legal S b (w+c) (xs.map f) := by
  induction xs generalizing w with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨by have := cost x; have := h.1; omega,?_,?_⟩
    · intro y hy rel
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      exact h.2.1 z hz (reflect x z rel)
    · simpa [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using ih h.2.2

theorem fundingForks {r v g : Nat} (sized : 1+2*r≤v) (big : 16≤v)
    (gain : v≤g+4) : v-8+(2*(max 2 r)+5) ≤ v+g := by omega

#print axioms moveOutsidersFirst
#print axioms additiveReplay
#print axioms fundingForks
end DecimalExchange
