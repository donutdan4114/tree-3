import TreeThree.UpperParts
import TreeThree.UpperLift
import TreeThree.UpperSlots

/-! At the first failed child match, store the unmatched forest in the
new label and leave the matched branches as actual recursive children. -/
namespace TreeThree.Upper

private def wrap (m : Nat) : Option Nat → Raw → Raw
  | none, x => x
  | some i, x => if i < m then .left x else x

private theorem wrap_valid {m : Nat} {vs : List Code} {a b : Code} {u x}
    (len : m = vs.length) (h : Valid a x) :
    Valid (expanded a b vs u) (wrap m u x) := by
  cases u with
  | none => exact h
  | some i =>
    by_cases l : i < m
    · simp [expanded,wrap,l,List.getElem?_eq_getElem (by omega : i < vs.length)]
      exact .left h
    · simpa [expanded,wrap,l,List.getElem?_eq_none (by omega : vs.length ≤ i)] using h

private theorem wrap_cost (m : Nat) (u : Option Nat) (x : Raw) : cost (wrap m u x) = cost x := by
  cases u with
  | none => rfl
  | some i => by_cases l : i < m <;> simp [wrap,l,cost]

private theorem wrap_reflect {m u x y} (e : Emb (wrap m u x) (wrap m u y)) : Emb x y := by
  cases u with
  | none => exact e
  | some i =>
    by_cases l : i < m
    · simpa [wrap,l,Emb.left_iff] using e
    · simpa [wrap,l] using e

private inductive Rewrite (t : Option Nat) (r : Raw → Raw → Prop) {m : Nat}
    (rs : Fin m → Raw → Raw → Prop) : Header where
  | old {u x} (ne : u ≠ t) : Rewrite t r rs u x [] u (wrap m u x)
  | replace {x y} (rep : r x y) : Rewrite t r rs t x [] t (wrap m t y)
  | hidden {x xs ys} (i : Fin m) (rep : Across (rs i) xs ys) :
      Rewrite t r rs t x xs (some i.val) (.right (.pair x (.bag ys)))

private theorem rewrite_reflect {t r} {m : Nat} {rs : Fin m → Raw → Raw → Prop}
    (lab : Reflects r) (each : ∀ i, Reflects (rs i)) :
    HeaderReflects (Rewrite t r rs) := by
  intro t₁ x₁ h₁ u y₁ t₂ x₂ h₂ y₂ left right e
  generalize eq : u = v at right
  cases left <;> cases right
  · cases eq
    exact ⟨rfl,wrap_reflect e,Match.nil ..⟩
  · exact (‹_ ≠ t› eq).elim
  · rename_i i h
    rw [eq] at e
    simp [wrap,i.isLt] at e
    exact (Emb.no_lr e).elim
  · exact (‹_ ≠ t› eq.symm).elim
  · exact ⟨rfl,lab ‹_› ‹_› (wrap_reflect e),Match.nil ..⟩
  · rename_i i h
    rw [eq] at e
    simp [wrap,i.isLt] at e
    exact (Emb.no_lr e).elim
  · rename_i i _ _
    rw [←eq] at e
    simp [wrap,i.isLt] at e
    exact (Emb.no_rl e).elim
  · rename_i i _ _ _
    rw [←eq] at e
    simp [wrap,i.isLt] at e
    exact (Emb.no_rl e).elim
  · rename_i i a _ j b
    have same : i = j := Fin.ext (Option.some.inj eq)
    subst j
    obtain ⟨sub,forest⟩ := Emb.pair_iff.mp (Emb.right_iff.mp e)
    exact ⟨rfl,sub,Across.lift a b (Emb.bag_iff.mp forest)
      (fun _ _ _ _ _ _ h k => each i h k)⟩

theorem Covers.guardedTree {a slots t x ps c vs b ys g}
    (guard : Keeps (rootType a slots t) g x)
    (chg : ChangesWith g a slots t c vs b ys) (label : Covers (rootType a slots t) c x)
    (children : Across (fun p v => Covers (.tree a slots) v p) ps vs) :
    Covers (.tree a slots) (.tree b ys) (.node t x ps) := by
  obtain ⟨r,reflect,total⟩ := label
  let rs (i : Fin ps.length) := (children.get i).choose
  have inv (i : Fin ps.length) : Reflects (rs i) := (children.get i).choose_spec.1
  apply liftCover (rewrite_reflect (t:=t) reflect inv)
  intro u y zs valid avoid
  cases valid with
  | node arity vy all =>
    by_cases same : u = t
    · subst u
      by_cases accepted : Emb x y
      · have fail : ¬Match Emb ps zs := fun m =>
          avoid (Emb.node_iff.mpr (Or.inl ⟨rfl,accepted,m⟩))
        obtain ⟨i,kept,rest,split,len,none⟩ := Match.fail fail
        let V := vs.get (i.cast children.len)
        let fee (z : Raw) := max 1 (cost z)
        obtain ⟨us,rep,good,small⟩ := Across.make (xs:=rest) (r:=rs i) (q:=V) cost fee (by
          intro z mem
          have ok := all z (split.mem_iff.mpr (List.mem_append.mpr (Or.inr mem)))
          obtain ⟨w,rep,vw,cheap⟩ := (children.get i).choose_spec.2 _ ok (none _ mem)
          have := ok.tree_pos
          exact ⟨w,rep,vw,by dsimp only [fee]; omega⟩)
        refine ⟨kept,rest,_,_,split,.hidden i rep,Or.inr (by rw [len]),?_,?_⟩
        · have at_i : vs[i.val]? = some V := List.getElem?_eq_getElem (i.cast children.len).isLt
          rw [chg]
          simp only [expanded,at_i]
          exact .right (.pair (guard _ vy accepted) (.bag good))
        · simp only [cost]
          exact Nat.add_le_add_left small _
      · obtain ⟨w,rep,vw,cheap⟩ := total y vy accepted
        refine ⟨zs,[],_,_,.of_eq (by simp),.replace rep,arity,?_,?_⟩
        · rw [chg, if_pos rfl]
          exact wrap_valid children.len vw
        · simpa only [wrap_cost,List.map_nil,List.sum_nil,Nat.add_zero] using cheap
    · refine ⟨zs,[],_,_,.of_eq (by simp),.old same,arity,?_,?_⟩
      · rw [chg, if_neg same]
        exact wrap_valid children.len vy
      · simp [wrap_cost]

theorem Covers.tree {a slots t x ps c vs b ys}
    (chg : Changes a slots t c vs b ys) (label : Covers (rootType a slots t) c x)
    (children : Across (fun p v => Covers (.tree a slots) v p) ps vs) :
    Covers (.tree a slots) (.tree b ys) (.node t x ps) :=
  guardedTree Keeps.full chg label children

end TreeThree.Upper

