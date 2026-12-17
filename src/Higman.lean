import MinimalBad
namespace NativeWQO
open MinimalBad

def Often (P : Nat → Prop) := ∀ k, ∃ n, k<n ∧ P n
def Increasing (s : Nat → Nat) := ∀ i j, i<j → s i<s j

theorem splitOften {P : Nat → Prop} (inf : Often P) (Q : Nat → Prop) :
    Often (fun n => P n ∧ Q n) ∨ Often (fun n => P n ∧ ¬Q n) := by
  classical
  by_cases yes : Often (fun n => P n ∧ Q n)
  · exact Or.inl yes
  · right
    obtain ⟨cut,none⟩ := Classical.not_forall.mp yes
    intro k
    obtain ⟨n,gt,ok⟩ := inf (max k cut)
    exact ⟨n,by omega,ok,fun h => none ⟨n,by omega,ok,h⟩⟩

theorem thin {P : Nat → Prop} (inf : Often P) :
    ∃ s, Increasing s ∧ ∀ i, P (s i) := by
  let s : Nat → Nat := Nat.rec (inf 0).choose (fun _ x => (inf x).choose)
  have grow (i : Nat) : s i<s (i+1) := (inf (s i)).choose_spec.1
  refine ⟨s,?_,?_⟩
  · intro i j lt
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases eq : i=j
      · subst i; exact grow j
      · exact Nat.lt_trans (ih (by omega)) (grow j)
  · intro i; cases i with
    | zero => exact (inf 0).choose_spec.2
    | succ i => exact (inf (s i)).choose_spec.2

/-- Infinite two-colour Ramsey for ordered pairs, with an explicit thinning map. -/
theorem ramsey (C : Nat → Nat → Prop) :
    ∃ s, Increasing s ∧ ((∀ i j, i<j → C (s i) (s j)) ∨
                          (∀ i j, i<j → ¬C (s i) (s j))) := by
  classical
  let Cell := {P : Nat → Prop // Often P}
  let top : Cell := ⟨fun _ => True,fun k => ⟨k+1,by omega,trivial⟩⟩
  let pick (c : Cell) := (c.property 0).choose
  let tone (c : Cell) := Often (fun n => c.val n ∧ C (pick c) n)
  let sub (c : Cell) (n : Nat) := c.val n ∧ pick c<n ∧ (C (pick c) n ↔ tone c)
  have inf (c : Cell) : Often (sub c) := by
    intro k
    by_cases b : tone c
    · obtain ⟨n,gt,ok,r⟩ := b (max k (pick c))
      exact ⟨n,by omega,ok,by omega,fun _ => b,fun _ => r⟩
    · have neg := (splitOften c.property (C (pick c))).resolve_left b
      obtain ⟨n,gt,ok,r⟩ := neg (max k (pick c))
      exact ⟨n,by omega,ok,by omega,fun h => (r h).elim,fun h => (b h).elim⟩
  let cell : Nat → Cell := Nat.rec top (fun _ c => ⟨sub c,inf c⟩)
  have nested {i j x : Nat} (ij : i≤j) (hx : (cell j).val x) : (cell i).val x := by
    induction j with
    | zero =>
      have eq : i=0 := by omega
      simpa [eq] using hx
    | succ j ih =>
      by_cases e : i=j+1
      · simpa [e] using hx
      · exact ih (by omega) hx.1
  have pair {i j : Nat} (lt : i<j) :
      pick (cell i)<pick (cell j) ∧ (C (pick (cell i)) (pick (cell j)) ↔ tone (cell i)) :=
    (nested (i:=i+1) (j:=j) (by omega) ((cell j).property 0).choose_spec.2).2
  rcases splitOften top.property (fun i => tone (cell i)) with yes|no
  · obtain ⟨s,inc,h⟩ := thin yes
    exact ⟨fun i => pick (cell (s i)),fun _ _ lt => (pair (inc _ _ lt)).1,
      Or.inl fun i j lt => (pair (inc i j lt)).2.mpr (h i).2⟩
  · obtain ⟨s,inc,h⟩ := thin no
    exact ⟨fun i => pick (cell (s i)),fun _ _ lt => (pair (inc _ _ lt)).1,
      Or.inr fun i j lt r => (h i).2 ((pair (inc i j lt)).2.mp r)⟩

theorem clique {α : Type} {R : α → α → Prop} (good : Good R) (f : Nat → α) :
    ∃ s, Increasing s ∧ ∀ i j, i<j → R (f (s i)) (f (s j)) := by
  obtain ⟨s,inc,alt⟩ := ramsey (fun i j => R (f i) (f j))
  exact ⟨s,inc,alt.resolve_right (good (fun i => f (s i)))⟩

inductive Sub {α : Type} (R : α → α → Prop) : List α → List α → Prop where
  | nil : Sub R [] []
  | skip : Sub R xs ys → Sub R xs (y::ys)
  | take : R x y → Sub R xs ys → Sub R (x::xs) (y::ys)

theorem nilSub {α : Type} {R : α → α → Prop} (ys : List α) : Sub R [] ys := by
  induction ys with
  | nil => exact .nil
  | cons _ _ ih => exact .skip ih

theorem mapSub {α β : Type} {R : β → β → Prop} (f : α → β) {u v : List α}
    (h : Sub (fun x y => R (f x) (f y)) u v) : Sub R (u.map f) (v.map f) := by
  induction h with
  | nil => exact .nil
  | skip _ ih => exact .skip ih
  | take rel _ ih => exact .take rel ih

theorem higman {α : Type} {R : α → α → Prop} (good : Good R) : Good (Sub R) := by
  classical
  intro original bad
  obtain ⟨f,fb,least⟩ := minimal List.length ⟨original,bad⟩
  have nonempty (i : Nat) : ∃ a xs, f i=a::xs := by
    cases e : f i with
    | nil => exact False.elim (fb i (i+1) (by omega) (e ▸ nilSub _))
    | cons a xs => exact ⟨a,xs,rfl⟩
  let a (i : Nat) := (nonempty i).choose
  let tail (i : Nat) := (nonempty i).choose_spec.choose
  have eqn (i : Nat) : f i=a i::tail i := (nonempty i).choose_spec.choose_spec
  let child (x y : List α) := ∃ a, y=a::x
  have tails := smallGood (child:=child) fb least (by
    rintro x _ ⟨a,rfl⟩; simp) (by rintro x y _ r ⟨a,rfl⟩; exact .skip r)
  obtain ⟨s,inc,heads⟩ := clique good a
  apply tails (fun i => ⟨tail (s i),s i,a (s i),eqn (s i)⟩)
  intro i j lt le
  apply fb (s i) (s j) (inc i j lt)
  rw [eqn (s i),eqn (s j)]
  exact .take (heads i j lt) le

#print axioms higman
end NativeWQO
