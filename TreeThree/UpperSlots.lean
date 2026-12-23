import TreeThree.UpperRaw

/-! A forbidden root using a fixed slot j changes only that slot and
the slots at smaller indices. A root of unrestricted arity may change
all finite slots. -/
namespace TreeThree.Upper

def expanded (base a : Code) (vs : List Code) : Option Nat → Code
  | none => base
  | some i => match vs[i]? with
    | none => base
    | some v => .sum base (.prod a (.bag v))

def ChangesWith (guard a : Code) (slots : List Code) (t : Option Nat) (c : Code)
    (vs : List Code) (b : Code) (ys : List Code) :=
  ∀ u, rootType b ys u =
    expanded (if u=t then c else rootType a slots u) guard vs u

def Changes (a : Code) (slots : List Code) (t : Option Nat) (c : Code)
    (vs : List Code) (b : Code) (ys : List Code) :=
  ChangesWith (rootType a slots t) a slots t c vs b ys

private theorem filled (a : Code) (xs vs : List Code) (i : Nat) :
    (fill a xs vs)[i]?.getD .empty =
      expanded (xs[i]?.getD .empty) a vs (some i) := by
  by_cases h : i < max xs.length vs.length
  · rw [get_fill _ _ _ _ h]
    rfl
  have a1 : (fill a xs vs)[i]? = none := List.getElem?_eq_none (by rw [length_fill]; omega)
  have a2 : xs[i]? = none := List.getElem?_eq_none (by omega)
  have a3 : vs[i]? = none := List.getElem?_eq_none (by omega)
  simp [a1,a2,a3,expanded]

theorem starGuard (g a c : Code) (slots vs : List Code) :
    ChangesWith g a slots none c vs c (fill g slots vs) := by
  intro u
  cases u with
  | none => rfl
  | some i => simpa only [rootType,reduceCtorEq,if_false] using filled g slots vs i

theorem starChange (a c : Code) (slots vs : List Code) :
    Changes a slots none c vs c (fill a slots vs) := starGuard a a c slots vs

theorem locate {i : Nat} {xs : List Code} {b : Code} (get : xs[i]? = some b) :
    ∃ lo hi, xs=lo++b::hi ∧ lo.length=i := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      have : x=b := Option.some.inj get
      exact ⟨[],xs,by rw [this]; rfl,rfl⟩
  | succ i ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨lo,hi,e,l⟩ := ih (xs:=xs) get
      exact ⟨x::lo,hi,by rw [e]; rfl,by rw [List.length_cons,l]⟩

theorem atSlot (a b : Code) (lo hi : List Code) :
    rootType a (lo++b::hi) (some lo.length) = b := by
  simp [rootType]

theorem finiteGuard (g a b c : Code) (lo hi vs : List Code)
    (same : vs.length=lo.length) :
    ChangesWith g a (lo++b::hi) (some lo.length) c vs a (fill g lo vs++c::hi) := by
  intro u
  have len : (fill g lo vs).length=lo.length := by rw [length_fill,same,Nat.max_self]
  cases u with
  | none => simp [rootType,expanded]
  | some i =>
    by_cases lt : i < lo.length
    · have ne : some i ≠ some lo.length := fun e => (Nat.ne_of_lt lt) (Option.some.inj e)
      rw [if_neg ne,rootType,rootType,List.getElem?_append_left (by omega :
          i < (fill g lo vs).length),List.getElem?_append_left lt]
      exact filled _ _ _ _
    have out : vs[i]?=none := List.getElem?_eq_none (by omega)
    rw [expanded,out]
    by_cases eq : i = lo.length
    · subst i
      rw [if_pos rfl,←len,atSlot]
    · rw [if_neg (fun e => eq (Option.some.inj e)),rootType,rootType,
        List.getElem?_append_right (by omega : (fill g lo vs).length ≤ i),
        List.getElem?_append_right (by omega : lo.length ≤ i),len]
      obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i-lo.length ≠ 0)
      rw [e]
      rfl

theorem finiteChange (a b c : Code) (lo hi vs : List Code)
    (same : vs.length=lo.length) :
    Changes a (lo++b::hi) (some lo.length) c vs a (fill b lo vs++c::hi) := by
  unfold Changes
  rw [atSlot]
  exact finiteGuard b a b c lo hi vs same

theorem treeChoice {a slots t c} {vs : List Code} {n : Nat}
    (non : rootType a slots t ≠ .empty) (arity : t = none ∨ t = some vs.length)
    (label : c ∈ R (rootType a slots t) n) (len : vs.length ≤ n)
    (all : ∀ v ∈ vs, v ∈ R (.tree a slots) n) :
    ∃ b ys, Code.tree b ys ∈ R (.tree a slots) (n+1) ∧ Changes a slots t c vs b ys := by
  rcases arity with rfl|rfl
  · exact ⟨_,_,mem_treeStar label len all,starChange a c slots vs⟩
  cases e : slots[vs.length]? with
  | none => exact (non (by simp [rootType,e])).elim
  | some b =>
    obtain ⟨lo,hi,rfl,same⟩ := locate e
    rw [←same,atSlot] at label
    have good := finiteChange a b c lo hi vs same.symm
    rw [same] at good
    exact ⟨_,_,mem_treeSlot label len same.symm all,good⟩

#print axioms treeChoice
end TreeThree.Upper
