import TreeThree.TagExactRay

/-! Count only the shapes strictly below the next allowance.
If the top affordable rank survives, the other ranks on the
distinguished chain are then known without further enumeration. -/
noncomputable section
namespace TreeThree.TagExact
open TreeResearch GlobalExchange TrioNext TagTail
open QuadPhase (Trio Match cost Play)
open ProfileTrees (E)
variable {x y z : Trio} {xs pre tail : List Trio} {t s b k n m : Nat} {P : Trio → Prop}
variable {i : Fin 3} {u : Bool}

theorem sameCost (h : shape x = shape y) : cost x = cost y :=
  le_antisymm (TrioNext.mono (shapeEq.mp h).1) (TrioNext.mono (shapeEq.mp h).2)

theorem spareEq (h : shape x = shape y) (a : Spare s P x) : Spare s P y :=
  ⟨(sameCost h).symm.trans_lt a.1,
    fun z p c e => a.2 z p c (law.trans (shapeEq.mp h).1 e)⟩

variable {a : Nat → Trio}

theorem Line.cover (l : Line b s P a) (j : Nat) (h : b ≤ j) :
    ∃ x, P x ∧ cost x = j :=
  ⟨a (j-b),(l.1 _).1,by rw [(l.1 _).2.1]; omega⟩

theorem tally (l : Line b s P a) {D : Finset (Set Trio)}
    (d : Catalog (fun x => P x ∧ Spare s P x) D)
    (h : s ≤ n) :
    ∃ C, Catalog (fun x => P x ∧ cost x < n) C ∧ C.card = D.card+(n-b) := by
  classical
  let g := fun i => shape (a i)
  let I := (Finset.range (n-b)).image g
  have dis : Disjoint D I := by
    apply Finset.disjoint_left.mpr
    intro r dr ri
    obtain ⟨x,⟨_,f⟩,e⟩ := (d r).mp dr
    obtain ⟨i,_,c⟩ := Finset.mem_image.mp ri
    exact (l.1 i).2.2 (spareEq (e.trans c.symm) f)
  have inj : Function.Injective g := by
    intro i j e
    have eq : cost (a i) = cost (a j) := sameCost e
    rw [(l.1 i).2.1,(l.1 j).2.1] at eq
    omega
  refine ⟨D ∪ I,?_,?_⟩
  · intro r
    rw [Finset.mem_union,d r]
    constructor
    · rintro (⟨x,⟨p,f⟩,e⟩|ri)
      · exact ⟨x,⟨p,f.1.trans_le h⟩,e⟩
      obtain ⟨i,hi,c⟩ := Finset.mem_image.mp ri
      have := Finset.mem_range.mp hi
      exact ⟨a i,⟨(l.1 _).1,by rw [(l.1 _).2.1]; omega⟩,c⟩
    · rintro ⟨x,⟨p,t⟩,e⟩
      by_cases f : Spare s P x
      · exact .inl ⟨x,⟨p,f⟩,e⟩
      obtain ⟨lo,u⟩ := l.2 x p f
      exact .inr (Finset.mem_image.mpr ⟨cost x-b,Finset.mem_range.mpr (by omega),u.symm.trans e⟩)
  · rw [Finset.card_union_of_disjoint dis]
    dsimp [I]
    rw [Finset.card_image_of_injective _ inj,Finset.card_range]

def Cheap (s : Nat) (P : Trio → Prop) (c : Nat) :=
  ∃ C, Catalog (fun x => P x ∧ cost x < s) C ∧ C.card = c

theorem Cheap.unique {c d : Nat} (p : Cheap s P c) (q : Cheap s P d) : c = d := by
  obtain ⟨C,f,rfl⟩ := p
  obtain ⟨D,g,rfl⟩ := q
  exact congrArg Finset.card (Finset.ext fun r => (f r).trans (g r).symm)

theorem arithmetic (l : Line b s P a) (lo : b ≤ s) (count : Formula s P m) :
    ∃ c, Cheap s P c ∧ m + s = 2*c+b+1 := by
  obtain ⟨D,F,d,f,len⟩ := count
  obtain ⟨C,c,e⟩ := tally l d (le_refl s)
  obtain ⟨G,g,p⟩ := tally l d (n:=s+D.card+1) (by omega)
  simp only [Nat.lt_succ_iff] at g
  have same : F = G := Finset.ext fun r => (f r).trans (g r).symm
  rw [same] at len
  exact ⟨C.card,⟨C,c,rfl⟩,by omega⟩

#print axioms tally
#print axioms arithmetic
end TreeThree.TagExact
end
