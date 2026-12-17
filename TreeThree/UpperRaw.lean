import TreeThree.UpperBound

/-!
Semantics of expression codes. Occurrences in a forest are indexed by
positions, and a matching may permute the positions. Tags distinguish
arbitrary child counts (none) from a fixed count (some i).
-/
namespace TreeThree.Upper

inductive Raw where
  | unit
  | left (x : Raw)
  | right (x : Raw)
  | pair (x y : Raw)
  | bag (xs : List Raw)
  | node (tag : Option Nat) (label : Raw) (xs : List Raw)
  deriving Repr

def cost : Raw → Nat
  | .unit => 0
  | .left x | .right x => cost x
  | .pair x y => cost x + cost y
  | .bag xs => (xs.map (fun x => max 1 (cost x))).sum
  | .node _ x xs => 1 + cost x + (xs.map cost).sum

def rootType (a : Code) (slots : List Code) : Option Nat → Code
  | none => a
  | some i => slots[i]?.getD .empty

inductive Valid : Code → Raw → Prop where
  | unit : Valid .unit .unit
  | left {a b x} (h : Valid a x) : Valid (.sum a b) (.left x)
  | right {a b x} (h : Valid b x) : Valid (.sum a b) (.right x)
  | pair {a b x y} (l : Valid a x) (r : Valid b y) : Valid (.prod a b) (.pair x y)
  | bag {a xs} (all : ∀ x ∈ xs, Valid a x) : Valid (.bag a) (.bag xs)
  | node {a slots t x} {xs : List Raw} (arity : t = none ∨ t = some xs.length)
      (label : Valid (rootType a slots t) x) (all : ∀ z ∈ xs, Valid (.tree a slots) z) :
      Valid (.tree a slots) (.node t x xs)

def Match (rel : α → β → Prop) (xs : List α) (ys : List β) :=
  ∃ f : Fin xs.length → Fin ys.length,
    (∀ i j, f i = f j → i = j) ∧ ∀ i, rel (xs.get i) (ys.get (f i))

inductive Emb : Raw → Raw → Prop where
  | unit : Emb .unit .unit
  | left {x y} (sub : Emb x y) : Emb (.left x) (.left y)
  | right {x y} (sub : Emb x y) : Emb (.right x) (.right y)
  | pair {x y u v} (l : Emb x u) (r : Emb y v) : Emb (.pair x y) (.pair u v)
  | bag {xs ys : List Raw} (f : Fin xs.length → Fin ys.length)
      (inj : ∀ i j, f i = f j → i = j) (sub : ∀ i, Emb (xs.get i) (ys.get (f i))) :
      Emb (.bag xs) (.bag ys)
  | node {t x y} {xs ys : List Raw} (label : Emb x y)
      (f : Fin xs.length → Fin ys.length) (inj : ∀ i j, f i = f j → i = j)
      (sub : ∀ i, Emb (xs.get i) (ys.get (f i))) :
      Emb (.node t x xs) (.node t y ys)
  | dive {t x y z ys} (mem : z ∈ ys) (emb : Emb x z) : Emb x (.node t y ys)

theorem Emb.left_iff {x y} : Emb (.left x) (.left y) ↔ Emb x y := by
  constructor
  · intro h; cases h; assumption
  · exact Emb.left

theorem Emb.right_iff {x y} : Emb (.right x) (.right y) ↔ Emb x y := by
  constructor
  · intro h; cases h; assumption
  · exact Emb.right

theorem Emb.no_lr {x y} : ¬Emb (.left x) (.right y) := fun h => by cases h

theorem Emb.no_rl {x y} : ¬Emb (.right x) (.left y) := fun h => by cases h

theorem Emb.node_iff {t u x y xs ys} :
    Emb (.node t x xs) (.node u y ys) ↔
      (t = u ∧ Emb x y ∧ Match Emb xs ys) ∨ ∃ z ∈ ys, Emb (.node t x xs) z := by
  constructor
  · intro h
    cases h with
    | node label f inj sub => exact Or.inl ⟨rfl,label,f,inj,sub⟩
    | dive mem e => exact Or.inr ⟨_,mem,e⟩
  · rintro (⟨rfl,label,f,inj,sub⟩|⟨z,mem,e⟩)
    · exact .node label f inj sub
    · exact .dive mem e

theorem Emb.bag_iff {xs ys} : Emb (.bag xs) (.bag ys) ↔ Match Emb xs ys := by
  constructor
  · intro e
    cases e with
    | bag f inj sub => exact ⟨f,inj,sub⟩
  · rintro ⟨f,inj,sub⟩
    exact .bag f inj sub

theorem Emb.pair_iff {x y u v} : Emb (.pair x y) (.pair u v) ↔ Emb x u ∧ Emb y v := by
  constructor
  · intro e
    cases e with
    | pair l r => exact ⟨l,r⟩
  · exact fun ⟨l,r⟩ => .pair l r

theorem Valid.tree_pos {a slots x} (ok : Valid (.tree a slots) x) : 1 ≤ cost x := by
  cases ok
  rw [cost]
  omega

/-- A relation suffices. All choices of representatives must reflect comparisons. -/
def Reflects (r : Raw → Raw → Prop) :=
  ∀ ⦃x y u v⦄, r x u → r y v → Emb u v → Emb x y

def Represents (q : Code) (r : Raw → Raw → Prop) (x : Raw) :=
  ∃ y, r x y ∧ Valid q y ∧ cost y ≤ cost x

def Covers (p q : Code) (bad : Raw) :=
  ∃ r : Raw → Raw → Prop, Reflects r ∧ ∀ x, Valid p x → ¬Emb bad x → Represents q r x

def three : Code := .tree (.sum .unit (.sum .unit .unit)) []

end TreeThree.Upper

