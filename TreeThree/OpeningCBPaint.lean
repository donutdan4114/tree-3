import TreeThree.Opening

/-! Mark a vertex by adjoining zero leaves. Recolour all old vertices one.
Two or more new leaves recover the marked location from their meet. -/
namespace TreeThree.OpeningCB
open TreeResearch Small MultiOrder

private def old {T : Bi} (m : Nat) (i : V T) : Fin (T.n+m) := ⟨i.val,by omega⟩
private def back {T : Bi} {m : Nat} (z : V T) (i : Fin (T.n+m)) : V T :=
  if h : i.val < T.n then ⟨i.val,h⟩ else z

variable {T : Bi} {m : Nat}

private theorem back_old (z : V T) (x : V T) : back z (old m x) = x := by
  simp [back,old]

private theorem old_back (z : V T) {x : Fin (T.n+m)} (h : x.val < T.n) :
    old m (back z x) = x := by
  ext
  simp [old,back,h]

private def inf (z : V T) (x y : Fin (T.n+m)) : Fin (T.n+m) :=
  if x=y then x else old m (T.meet (back z x) (back z y))

private theorem inf_id (z : V T) (x : Fin (T.n+m)) : inf z x x = x := if_pos rfl

private theorem inf_symm (z : V T) (x y : Fin (T.n+m)) : inf z x y = inf z y x := by
  by_cases eq : x=y
  · rw [eq]
  simp [inf,eq,Ne.symm eq,T.comm (back z x) (back z y)]

private theorem back_inf (z : V T) (x y : Fin (T.n+m)) :
    back z (inf z x y) = T.meet (back z x) (back z y) := by
  by_cases eq : x=y
  · rw [eq,inf_id,T.idem]
  rw [inf,if_neg eq,back_old]

private theorem inf_lt (z : V T) {x y : Fin (T.n+m)} (ne : x ≠ y) :
    (inf z x y).val < T.n := by
  rw [inf,if_neg ne]
  exact (T.meet (back z x) (back z y)).isLt

private theorem inf_assoc (z : V T) (x y w : Fin (T.n+m)) :
    inf z (inf z x y) w = inf z x (inf z y w) := by
  have right : back z (inf z (inf z x y) w) = back z (inf z x (inf z y w)) := by
    rw [back_inf,back_inf,back_inf,back_inf,T.assoc]
  by_cases h : x=y ∧ y=w
  · rw [h.1,h.2,inf_id]
  have a : (inf z (inf z x y) w).val < T.n := by
    by_cases cmp : inf z x y = w
    · have neq : x ≠ y := by
        intro e
        rw [e,inf_id] at cmp
        exact h ⟨e,cmp⟩
      rw [←cmp,inf_id]
      exact inf_lt z neq
    exact inf_lt z cmp
  have b : (inf z x (inf z y w)).val < T.n := by
    by_cases cmp : x = inf z y w
    · have neq : y ≠ w := by
        intro e
        rw [←e,inf_id] at cmp
        exact h ⟨cmp,e⟩
      rw [cmp,inf_id]
      exact inf_lt z neq
    exact inf_lt z cmp
  exact (old_back z a).symm.trans ((congrArg (old m) right).trans (old_back z b))

private theorem inf_linear (z : V T) (x y w : Fin (T.n+m))
    (a : inf z x w = x) (b : inf z y w = y) :
    inf z x y = x ∨ inf z y x = y := by
  by_cases e : x=w
  · exact Or.inr (by rwa [e])
  by_cases f : y=w
  · exact Or.inl (by rwa [f])
  by_cases g : x=y
  · exact Or.inl (by rw [g,inf_id])
  have xa := inf_lt z e
  have yb := inf_lt z f
  rw [a] at xa
  rw [b] at yb
  rcases T.ancestorsLinear (back z x) (back z y) (back z w)
    (by rw [←back_inf,a]) (by rw [←back_inf,b]) with c|c
  · exact Or.inl (by rw [inf,if_neg g,c,old_back z xa])
  · exact Or.inr (by rw [inf,if_neg (Ne.symm g),c,old_back z yb])

def paint (T : Bi) (z : V T) (m : Nat) : Bi where
  n := T.n+m
  nonempty := by have := T.nonempty; omega
  colour i := if i.val < T.n then 1 else 0
  meet := inf z
  idem := inf_id z
  comm := inf_symm z
  assoc := inf_assoc z
  ancestorsLinear := inf_linear z

private def tip (T : Bi) (i : Fin m) : Fin (T.n+m) := ⟨T.n+i.val,by omega⟩

private theorem tip_lt (T : Bi) (i : Fin m) : ¬(tip T i).val < T.n := by
  simp [tip]

private theorem tip_inj {i j : Fin m} (h : tip T i = tip T j) : i=j := by
  have eq := congrArg Fin.val h
  simp only [tip] at eq
  exact Fin.ext (by omega)

private theorem tip_colour (T : Bi) (z : V T) (i : Fin m) :
    (paint T z m).colour (tip T i) = 0 := if_neg (tip_lt T i)

private theorem tip_meet {z : V T} {x y : Fin (T.n+m)} (ne : x ≠ y)
    (hx : (paint T z m).colour x = 0) (hy : (paint T z m).colour y = 0) :
    (paint T z m).meet x y = old m z := by
  have a : ¬ x.val < T.n := fun h => (by decide : (1 : Bit) ≠ 0)
    ((show (paint T z m).colour x = 1 from if_pos h).symm.trans hx)
  have b : ¬ y.val < T.n := fun h => (by decide : (1 : Bit) ≠ 0)
    ((show (paint T z m).colour y = 1 from if_pos h).symm.trans hy)
  change inf z x y = _
  rw [inf,if_neg ne,back,dif_neg a,back,dif_neg b,T.idem]

theorem terminal {z : V T} {x y : V (paint T z m)} (h : (paint T z m).colour x = 0) :
    ¬ Above (paint T z m) x y := by
  rintro ⟨eq,ne⟩
  have lt := inf_lt z (m:=m) (x:=x) (y:=y) ne
  change inf z x y = x at eq
  rw [eq] at lt
  exact (by decide : (1 : Bit) ≠ 0) ((show (paint T z m).colour x = 1 from if_pos lt).symm.trans h)

theorem marked (T : Bi) (z : V T) (hm : 0 < m) : hit (paint T z m) := by
  intro all
  have eq := (tip_colour T z (⟨0,hm⟩ : Fin m)).symm.trans (all _)
  contradiction

variable {S : Bi} {z : V S} {w : V T} {n : Nat}

theorem markCount (h : E (paint S z m) (paint T w n)) : m ≤ n := by
  obtain ⟨e⟩ := h
  have hi (i : Fin m) : T.n ≤ (e.f (tip S i)).val := by
    apply Nat.le_of_not_gt
    intro bad
    have eq := (e.label (tip S i)).trans (tip_colour S z i)
    exact (by decide : (1 : Bit) ≠ 0)
      ((show (paint T w n).colour (e.f (tip S i)) = 1 from if_pos bad).symm.trans eq)
  let f (i : Fin m) : Fin n :=
    ⟨(e.f (tip S i)).val - T.n,by
      have a : (e.f (tip S i)).val < T.n+n := (e.f (tip S i)).isLt
      have := hi i
      omega⟩
  apply NativeChildren.finiteInjection f
  intro i j h
  have eq := congrArg Fin.val h
  have a := hi i
  have b := hi j
  simp only [f] at eq
  exact tip_inj (e.inj (Fin.ext (by omega)))

/-- In an embedding, every old vertex lands among the old vertices.
The common parent of any two marked tips identifies the old mark. -/
theorem readBack (hm : 2 ≤ m) (h : E (paint S z m) (paint T w n)) :
    ∃ f : Embedding (flat S) (flat T), f.f z = w := by
  obtain ⟨e⟩ := h
  have hi (x : V S) : (e.f (old m x)).val < T.n := by
    by_contra bad
    have eq := e.label (old m x)
    have a : (paint T w n).colour (e.f (old m x)) = 0 := if_neg bad
    have b : (paint S z m).colour (old m x) = 1 := if_pos x.isLt
    exact (by decide : (0 : Bit) ≠ 1) (a.symm.trans (eq.trans b))
  let f (x : V S) := back w (m:=n) (e.f (old m x))
  have inj : ∀ {x y}, f x = f y → x=y := by
    intro x y h
    have eq := congrArg (old n) h
    unfold f at eq
    rw [old_back w (hi x),old_back w (hi y)] at eq
    exact Fin.ext (congrArg (@Fin.val (S.n+m)) (e.inj eq))
  refine ⟨⟨f,inj,fun _ => rfl,?_⟩,?_⟩
  · intro x y
    change f (S.meet x y) = T.meet (f x) (f y)
    have a : (paint S z m).meet (old m x) (old m y) = old m (S.meet x y) := by
      change inf z (old m x) (old m y) = _
      by_cases eq : x=y
      · rw [eq,inf_id,S.idem]
      have ne : old m x ≠ old m y := fun h => eq (Fin.ext (congrArg (@Fin.val (S.n+m)) h))
      rw [inf,if_neg ne,back_old,back_old]
    unfold f
    rw [←a,e.infimum]
    exact back_inf w _ _
  · let i : Fin m := ⟨0,by omega⟩
    let j : Fin m := ⟨1,by omega⟩
    have ne : tip S i ≠ tip S j := fun h => (by decide : 0 ≠ 1) (congrArg Fin.val (tip_inj h))
    have a := tip_colour S z i
    have b := tip_colour S z j
    have eq := e.infimum (tip S i) (tip S j)
    rw [tip_meet ne a b,tip_meet (fun h => ne (e.inj h)) ((e.label _).trans a)
      ((e.label _).trans b)] at eq
    change back w (m:=n) (e.f (old m z)) = w
    rw [eq,back_old]

#print axioms paint
#print axioms markCount
#print axioms readBack
end TreeThree.OpeningCB
