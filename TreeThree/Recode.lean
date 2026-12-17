import TreeThree.Deficit

/-! Partition a controlled bad sequence by the first visit to a
full-dimensional class. After the visit we can remove that class
and use smaller-dimensional classes in its place. -/
namespace TreeThree.Classes
open TreeResearch
open CombReplay (fits)

theorem sameLength {x y : List Nat} (h : fits x y) : x.length = y.length := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [fits]
  | cons x xs ih =>
    cases y with
    | nil => contradiction
    | cons y ys => exact congrArg Nat.succ (ih h.2)

def skip (used i : Nat) := if i < used then i else i-1

def recode (x : Cell) (l : Nat) (y : Cell) : Cell :=
  if y.vec.length = x.vec.length then
    if y.id = x.id then
      let d := defect x.vec y.vec
      ⟨l+d.id,d.vec⟩
    else ⟨skip x.id y.id, y.vec⟩
  else y

inductive Code (x : Cell) (l : Nat) (y : Cell) : Cell → Prop
  | short (dim : y.vec.length+1 = x.vec.length) (tag : y.id < l) : Code x l y y
  | other (dim : y.vec.length = x.vec.length) (ne : y.id ≠ x.id) :
      Code x l y ⟨skip x.id y.id,y.vec⟩
  | drop (dim : y.vec.length = x.vec.length) (eq : y.id = x.id)
      (bad : ¬fits x.vec y.vec)
      (length : (defect x.vec y.vec).vec.length+1 = x.vec.length) :
      Code x l y ⟨l+(defect x.vec y.vec).id,(defect x.vec y.vec).vec⟩

theorem recode_ok {m k l z : Nat} {x y : Cell}
    (dim : x.vec.length = m) (tag : x.id < k+1) (fee : cost x ≤ z)
    (hy : room m (k+1) l y) (bad : ¬below x y) :
    Code x l y (recode x l y) ∧ room m k (l+z) (recode x l y) ∧
    cost (recode x l y) ≤ cost y := by
  rcases hy with ⟨d,i⟩|⟨d,i⟩
  · have eq : y.vec.length = x.vec.length := d.trans dim.symm
    by_cases e : y.id = x.id
    · have no : ¬fits x.vec y.vec := fun h => bad ⟨e.symm,h⟩
      obtain ⟨lo,sz,sh⟩ := defect_ok eq.symm no
      simp only [recode,if_pos eq, if_pos e]
      refine ⟨.drop eq e no sz,Or.inr ⟨sz.trans dim,?_⟩,sh⟩
      exact Nat.add_lt_add_left (lo.trans_le fee) l
    · simp only [recode,if_pos eq, if_neg e]
      refine ⟨.other eq e,Or.inl ⟨d,?_⟩,Nat.le_refl _⟩
      simp only [skip]
      split <;> omega
  · have ne : y.vec.length ≠ x.vec.length := by omega
    simp only [recode, if_neg ne]
    exact ⟨.short (by omega) i, Or.inr ⟨d, by omega⟩, Nat.le_refl _⟩

theorem reflect {l : Nat} {x y z a b : Cell} (ha : Code x l y a) (hb : Code x l z b)
    (cmp : below a b) : below y z := by
  have len := sameLength cmp.2
  cases ha <;> cases hb <;> simp only [below] at cmp <;> try simp only at len
  · exact cmp
  · omega
  · omega
  · omega
  · refine ⟨?_,cmp.2⟩
    unfold skip at cmp
    split at cmp <;> split at cmp <;> omega
  · omega
  · omega
  · omega
  · rename_i d₁ e₁ b₁ _ d₂ e₂ b₂ _
    exact ⟨e₁.trans e₂.symm,defect_reflect d₁.symm d₂.symm b₁ b₂
      ⟨Nat.add_left_cancel cmp.1,cmp.2⟩⟩

/-- Transport controlled badness across an order-reflecting map that
does not increase cost. Local hypotheses suffice. -/
theorem transfer {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
    {a : α → Nat} {b : β → Nat} {t : Nat} {xs : List α} (f : α → β) (h : Legal R a t xs)
    (ref : ∀ x∈xs, ∀ y∈xs, S (f x) (f y) → R x y) (fit : ∀ x∈xs, b (f x) ≤ a x) :
    Legal S b t (xs.map f) := by
  induction xs generalizing t with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨(fit x (.head _)).trans h.1,?_,ih h.2.2 ?_ ?_⟩
    · intro z hz cmp
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
      exact h.2.1 y hy (ref x (.head _) y (.tail _ hy) cmp)
    · intro a ha b hb; exact ref a (.tail _ ha) b (.tail _ hb)
    · intro a ha; exact fit a (.tail _ ha)

theorem release {m k l z : Nat} {x : Cell} {ys : List Cell}
    (dim : x.vec.length = m) (ok : play z (x::ys))
    (h : fitsRoom m (k+1) l (x::ys)) :
    ∃ zs, play (z+1) zs ∧ fitsRoom m k (l+z) zs ∧ zs.length = ys.length := by
  have tag : x.id < k+1 := by
    rcases h x (.head _) with a|a <;> omega
  have code (y) (hy : y ∈ ys) :=
    recode_ok dim tag ok.1 (h y (.tail _ hy)) (ok.2.1 y hy)
  refine ⟨ys.map (recode x l),transfer _ ok.2.2
    (fun a ha b hb => reflect (code a ha).1 (code b hb).1)
    (fun a ha => (code a ha).2.2),?_,List.length_map _⟩
  intro y hy
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
  exact (code a ha).2.1

end TreeThree.Classes
