import TreeThree.EJPlan

/-! The same two local restrictions follow from avoiding either
three-armed J pattern or the second L pattern. At a root with a direct zero and at least
two old children, those children have no zero below them. -/
namespace TreeThree.EJ
open NativeBranches FundingShapes

def test (k : Nat) := graft C (fun i : Fin 3 => if i.val < k then leaf B else leaf C)
def angled := fork C (leaf C) (unary C (leaf B))
def Good (X : Bi) := ¬ Enters (test 2) X ∨ ¬ Enters (test 1) X ∨ ¬ Enters angled X

theorem down {X Y : Bi} (h : Good Y) (e : Enters X Y) : Good X :=
  h.imp (fun a b => a (into b e))
    (fun g => g.imp (fun a b => a (into b e)) (fun a b => a (into b e)))

theorem here (x : Old) : Enters (leaf C) (source x) := by
  cases x
  exact (constructorLaw ..).mpr (.inl ⟨rfl,Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩)

theorem above (x : Old) (h : Has (source x)) : Enters (unary C (leaf B)) (source x) := by
  cases x with
  | node ks xs =>
    rw [source] at h ⊢
    obtain ⟨i,hit⟩ := hasNode.mp h
    exact (constructorLaw ..).mpr (.inl
      ⟨rfl,fun _ => i,fun _ _ _ => Subsingleton.elim (α:=Fin 1) _ _,fun _ => hit⟩)

theorem distinct3 (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 :=
  (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) i

def assign3 {n : Nat} (i j k : Fin n) (a : Fin 3) :=
  if a=0 then i else if a=1 then j else k

theorem inj3 {n : Nat} {i j k : Fin n} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ∀ x y, assign3 i j k x = assign3 i j k y → x=y := by
  intro x y
  rcases distinct3 x with rfl|rfl|rfl <;> rcases distinct3 y with rfl|rfl|rfl <;>
    simp [assign3,ij,ik,jk,Ne.symm ij,Ne.symm ik,Ne.symm jk]

theorem forbidden {n : Nat} {xs : Fin n → Bi} (good : Good (graft C xs))
    {i j k : Fin n} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (h₁ : Has (xs i)) (h₂ : Has (xs j)) (h₃ : Enters (leaf C) (xs j))
    (h₄ : Enters (leaf C) (xs k)) (h₅ : Enters (unary C (leaf B)) (xs j)) : False := by
  rcases good with no|no|no
  · apply no
    apply (constructorLaw ..).mpr
    refine .inl ⟨rfl,assign3 i j k,inj3 ij ik jk,?_⟩
    intro a
    rcases distinct3 a with rfl|rfl|rfl
    · exact h₁
    · exact h₂
    exact h₄
  · apply no
    apply (constructorLaw ..).mpr
    refine .inl ⟨rfl,assign3 i j k,inj3 ij ik jk,?_⟩
    intro a
    rcases distinct3 a with rfl|rfl|rfl
    · exact h₁
    · exact h₃
    exact h₄
  apply no
  apply (constructorLaw ..).mpr
  have choices := (by decide : ∀ a : Fin 2, a=0 ∨ a=1)
  refine .inl ⟨rfl,fun a => if a=0 then k else j,?_,?_⟩
  · intro a b
    rcases choices a with rfl|rfl <;> rcases choices b with rfl|rfl <;>
      simp [jk,Ne.symm jk]
  intro a
  rcases choices a with rfl|rfl
  · exact h₄
  exact h₅

private theorem another {m : Nat} (hm : 2 ≤ m) (i : Fin m) : ∃ j, i ≠ j := by
  by_cases h : i.val=0
  · exact ⟨⟨1,by omega⟩,by apply Fin.ne_of_val_ne; simp only; omega⟩
  exact ⟨⟨0,by omega⟩,by apply Fin.ne_of_val_ne; simp only; omega⟩

private theorem third {m : Nat} (hm : 3 ≤ m) (i j : Fin m) : ∃ k, i ≠ k ∧ j ≠ k := by
  by_cases h : i.val=0 ∨ j.val=0
  · by_cases g : i.val=1 ∨ j.val=1
    · exact ⟨⟨2,by omega⟩,by apply Fin.ne_of_val_ne; simp only; omega,by apply Fin.ne_of_val_ne; simp only; omega⟩
    exact ⟨⟨1,by omega⟩,by apply Fin.ne_of_val_ne; simp only; omega,by apply Fin.ne_of_val_ne; simp only; omega⟩
  exact ⟨⟨0,by omega⟩,by apply Fin.ne_of_val_ne; simp only; omega,by apply Fin.ne_of_val_ne; simp only; omega⟩

variable {m : Nat} {xs : Fin m → Old} {ks : List Nat}

theorem childGood (g : Good (source (.node ks xs))) (i : Fin m) : Good (source (xs i)) := by
  rw [source] at g
  have e := rootChild (a:=join (fun i => source (xs i)) (stars ks)) (i.castAdd ks.length)
  rw [join_left] at e
  exact down g e

theorem single (g : Good (source (.node ks xs))) (hm : 3 ≤ m)
    (i j : Fin m) (a : Has (source (xs i))) (b : Has (source (xs j))) : i=j := by
  by_contra ne
  obtain ⟨k,ik,jk⟩ := third hm i j
  rw [source] at g
  exact forbidden g (i:=i.castAdd _) (j:=j.castAdd _) (k:=k.castAdd _)
    (by apply Fin.ne_of_val_ne; simp; omega) (by apply Fin.ne_of_val_ne; simp; omega) (by apply Fin.ne_of_val_ne; simp; omega) (by rw [join_left]; exact a)
    (by rw [join_left]; exact b) (by rw [join_left]; exact here _)
    (by rw [join_left]; exact here _) (by rw [join_left]; exact above _ b)

theorem unmarked (g : Good (source (.node ks xs))) (pos : 0 < ks.length) (hm : 2 ≤ m)
    (i : Fin m) : ¬ Has (source (xs i)) := by
  intro h
  obtain ⟨j,ij⟩ := another hm i
  rw [source] at g
  exact forbidden g (i:=Fin.natAdd m ⟨0,pos⟩) (j:=i.castAdd _) (k:=j.castAdd _)
    (by apply Fin.ne_of_val_ne; simp; omega) (by apply Fin.ne_of_val_ne; simp; omega) (by apply Fin.ne_of_val_ne; simp; omega) (by rw [join_right]; exact hasRoot _)
    (by rw [join_left]; exact h) (by rw [join_left]; exact here _)
    (by rw [join_left]; exact here _) (by rw [join_left]; exact above _ h)

end TreeThree.EJ
