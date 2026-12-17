import Std

namespace TreeResearch

/-- Finite, nonempty meet tree. The order is x ≤ y iff meet x y = x. -/
structure Tree (q : Nat) where
  n : Nat
  nonempty : 0 < n
  colour : Fin n → Fin q
  meet : Fin n → Fin n → Fin n
  idem : ∀ x, meet x x = x
  comm : ∀ x y, meet x y = meet y x
  assoc : ∀ x y z, meet (meet x y) z = meet x (meet y z)
  ancestorsLinear : ∀ x y z, meet x z = x → meet y z = y →
    meet x y = x ∨ meet y x = y

structure Embedding {q : Nat} (s t : Tree q) where
  f : Fin s.n → Fin t.n
  inj : ∀ {x y}, f x = f y → x = y
  label : ∀ x, t.colour (f x) = s.colour x
  infimum : ∀ x y, f (s.meet x y) = t.meet (f x) (f y)

def Embedding.comp {q : Nat} {a b c : Tree q}
    (g : Embedding b c) (h : Embedding a b) : Embedding a c where
  f x := g.f (h.f x)
  inj eq := h.inj (g.inj eq)
  label x := (g.label (h.f x)).trans (h.label x)
  infimum x y := (congrArg g.f (h.infimum x y)).trans (g.infimum (h.f x) (h.f y))

def Legal {α : Type} (le : α → α → Prop) (weight : α → Nat) : Nat → List α → Prop
  | _, [] => True
  | k, x :: xs => weight x ≤ k ∧ (∀ y ∈ xs, ¬ le x y) ∧ Legal le weight (k+1) xs

def TreeLegal {q : Nat} (k : Nat) (xs : List (Tree q)) : Prop :=
  Legal (fun s t => Nonempty (Embedding s t)) Tree.n k xs

def IsTREE (q n : Nat) : Prop :=
  (∃ xs : List (Tree q), TreeLegal 1 xs ∧ xs.length = n) ∧
  (∀ xs : List (Tree q), TreeLegal 1 xs → xs.length ≤ n)

variable {α : Type} {le : α → α → Prop} {w : α → Nat}

theorem relax {k j : Nat} {xs : List α} (h : Legal le w k xs) (hk : k ≤ j) :
    Legal le w j xs := by
  induction xs generalizing k j with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨ha, bad, tail⟩ := h
    exact ⟨Nat.le_trans ha hk, bad, ih tail (by omega)⟩

/-- A playable strict extension can be inserted before the proposed move. -/
theorem insertExtension (trans : ∀ {a b c}, le a b → le b c → le a c)
    {x y : α} {xs : List α} {k : Nat} (play : Legal le w k (x :: xs))
    (fits : w y ≤ k) (hxy : le x y) (hyx : ¬ le y x) :
    Legal le w k (y :: x :: xs) := by
  refine ⟨fits, ?_, relax play (by omega)⟩
  intro t ht he
  rcases List.mem_cons.mp ht with eq | mem
  · subst t
    exact hyx he
  · exact play.2.1 t mem (trans hxy he)

/-- A norm-nonincreasing reflection sends legal suffixes to legal suffixes. -/
theorem transfer {β : Type} {le' : β → β → Prop} {w' : β → Nat} (f : α → β)
    (reflects : ∀ {x y}, le' (f x) (f y) → le x y)
    (weight : ∀ x, w' (f x) ≤ w x) {k : Nat} {xs : List α} (h : Legal le w k xs) :
    Legal le' w' k (xs.map f) := by
  induction xs generalizing k with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨fits, bad, tail⟩ := h
    refine ⟨Nat.le_trans (weight a) fits, ?_, ih tail⟩
    intro y hy e
    obtain ⟨z, hz, eq⟩ := List.mem_map.mp hy
    subst y
    exact bad z hz (reflects e)

end TreeResearch

namespace TreeResearch.Fan

/-- Codes 0 and 1 are the two singleton colours; n+2 is the mixed
star with n+1 leaves. Its actual weight is its code when nontrivial. -/
def leF (a b : Nat) : Prop := a = b ∨ (2 ≤ b ∧ a ≤ b)
def wt (a : Nat) := max 1 a

theorem singletonEnd {x : Nat} {xs : List Nat}
    (hx : x < 2) (bad : (x::xs).Pairwise (fun a b => ¬ leF a b)) :
    (x::xs).length ≤ 2 := by
  cases xs with
  | nil => simp
  | cons y ys =>
    cases ys with
    | nil => simp
    | cons z zs =>
      obtain ⟨bx, tail⟩ := List.pairwise_cons.mp bad
      have xy := bx y (by simp)
      have xz := bx z (by simp)
      have yz := (List.pairwise_cons.mp tail).1 z (by simp)
      simp only [leF, not_or, not_and] at xy xz yz
      omega

theorem boundedLength (n : Nat) (xs : List Nat)
    (bad : xs.Pairwise (fun a b => ¬ leF a b))
    (bound : ∀ a ∈ xs, a ≤ n+1) : xs.length ≤ n+2 := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp
    | cons a as => exact singletonEnd (by have := bound a (by simp); omega) bad
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons a as =>
      by_cases ha : a < 2
      · have h := singletonEnd ha bad
        omega
      · obtain ⟨head, tail⟩ := List.pairwise_cons.mp bad
        have hbound := bound a (by simp)
        have rest := ih as tail (by
          intro y hy
          have h := head y hy
          simp only [leF, not_or, not_and] at h
          omega)
        simp only [List.length_cons]
        omega

theorem pairwiseOfLegal {k : Nat} {xs : List Nat}
    (h : Legal leF wt k xs) : xs.Pairwise (fun a b => ¬ leF a b) := by
  induction xs generalizing k with
  | nil => exact .nil
  | cons a as ih => exact List.pairwise_cons.mpr ⟨h.2.1, ih h.2.2⟩

theorem upper (n : Nat) (xs : List Nat) (h : Legal leF wt (n+2) xs) :
    xs.length ≤ n+3 := by
  apply boundedLength (n+1) xs (pairwiseOfLegal h)
  cases xs with
  | nil => simp
  | cons a as =>
    have ha : a ≤ n+2 := Nat.le_trans (Nat.le_max_right 1 a) h.1
    intro y hy
    rcases List.mem_cons.mp hy with eq | mem
    · omega
    · have hb := h.2.1 y mem
      simp only [leF, not_or, not_and] at hb
      omega

def witness : Nat → List Nat
  | 0 => [0,1]
  | n+1 => (n+2) :: witness n

theorem witnessBound (n : Nat) : ∀ y ∈ witness n, y ≤ n+1 := by
  induction n with
  | zero => simp [witness]
  | succ n ih =>
    intro y hy
    rcases List.mem_cons.mp hy with eq | mem
    · omega
    · have := ih y mem
      omega

theorem witnessLegal (n : Nat) : Legal leF wt (n+1) (witness n) := by
  induction n with
  | zero => simp [witness, Legal, leF, wt]
  | succ n ih =>
    refine ⟨by simp [wt], ?_, relax ih (by omega)⟩
    intro y hy e
    have := witnessBound n y hy
    rcases e with eq | ⟨_,h⟩ <;> omega

theorem witnessLength (n : Nat) : (witness n).length = n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [witness, ih]

/-- At turn n+2 the mixed-star residual has exact optimal suffix length n+3. -/
theorem optimum (n : Nat) :
    (∃ xs, Legal leF wt (n+2) xs ∧ xs.length = n+3) ∧
    (∀ xs, Legal leF wt (n+2) xs → xs.length ≤ n+3) :=
  ⟨⟨witness (n+1), witnessLegal (n+1), witnessLength (n+1)⟩, upper n⟩

end TreeResearch.Fan
