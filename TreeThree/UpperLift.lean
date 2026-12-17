import TreeThree.UpperMatch

/-!
Separate a rewritten node into its new label, which may contain hidden
subtrees, and its actual children, which are processed recursively.
-/
namespace TreeThree.Upper

abbrev Header := Option Nat → Raw → List Raw → Option Nat → Raw → Prop

def HeaderReflects (r : Header) :=
  ∀ ⦃t x hidden u y s z other w⦄, r t x hidden u y → r s z other u w → Emb y w →
    t = s ∧ Emb x z ∧ Match Emb hidden other

def HeaderTotal (r : Header) (a : Code) (slots : List Code) (bad : Raw)
    (b : Code) (ys : List Code) :=
  ∀ t x xs, Valid (.tree a slots) (.node t x xs) → ¬Emb bad (.node t x xs) →
    ∃ kept hidden u y, xs.Perm (kept ++ hidden) ∧ r t x hidden u y ∧
      (u = none ∨ u = some kept.length) ∧ Valid (rootType b ys u) y ∧
      cost y ≤ cost x + (hidden.map cost).sum

inductive Lift (r : Header) : Raw → Raw → Prop where
  | node {t x} {xs kept hidden : List Raw} {u y} {ys : List Raw}
      (split : xs.Perm (kept ++ hidden)) (h : r t x hidden u y)
      (len : kept.length = ys.length)
      (each : ∀ i : Fin kept.length, Lift r (kept.get i) (ys.get (i.cast len))) :
      Lift r (.node t x xs) (.node u y ys)

theorem liftReflects {r : Header} (reflect : HeaderReflects r) : Reflects (Lift r) := by
  intro x y u v a b e
  induction b generalizing x u with
  | @node s z zs kept' hidden' t w ws ps h len each ih =>
    cases a with
    | @node l d ds ks hs j f fs pd g ld kids =>
      rcases Emb.node_iff.mp e with ⟨rfl,labels,m⟩ | ⟨child,hc,dive⟩
      · obtain ⟨rfl,sub,other⟩ := reflect g h labels
        have kept : Match Emb ks kept' := by
          obtain ⟨map_,inj,ok⟩ := m
          refine ⟨fun i => (map_ (i.cast ld)).cast len.symm,?_,?_⟩
          · intro i j eq
            have hv := congrArg Fin.val eq
            have id := inj (i.cast ld) (j.cast ld) (Fin.ext hv)
            have val := congrArg Fin.val id
            exact Fin.ext val
          · intro i
            exact ih _ (kids i) (ok _)
        exact Emb.node_iff.mpr (Or.inl ⟨rfl,sub,Match.reorder pd ps (kept.append other)⟩)
      · obtain ⟨i,rfl⟩ := List.get_of_mem hc
        have mem := ps.mem_iff.mpr (List.mem_append.mpr
          (Or.inl (kept'.get_mem (i.cast len.symm))))
        exact .dive mem (ih _ (Lift.node pd g ld kids) dive)

theorem cost_member {xs : List Raw} {x : Raw} (h : x ∈ xs) :
    cost x ≤ (xs.map cost).sum := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl|mem
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih mem) (Nat.le_add_left _ _)

private theorem sumAppend (xs ys : List Nat) : (xs++ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [ih,Nat.add_assoc]

theorem liftCover {r : Header} {a slots bad b ys}
    (reflect : HeaderReflects r) (total : HeaderTotal r a slots bad b ys) :
    Covers (.tree a slots) (.tree b ys) bad := by
  refine ⟨Lift r,liftReflects reflect,?_⟩
  intro z
  induction eq : cost z using Nat.strongRecOn generalizing z with
  | ind n ih =>
    intro valid avoid
    cases z with
    | node t x xs =>
      obtain ⟨kept,hidden,u,y,split,head,arity,label,cheap⟩ := total t x xs valid avoid
      cases valid with
      | node _ _ all =>
        have next : ∀ child ∈ kept, Represents (.tree b ys) (Lift r) child := by
          intro child mem
          have below := split.mem_iff.mpr (List.mem_append.mpr (Or.inl mem))
          have lt : cost child < n := by
            have := cost_member below
            rw [cost] at eq
            omega
          exact ih _ lt child rfl (all _ below) (fun e => avoid (.dive below e))
        obtain ⟨us,items,ok,le⟩ := Across.make cost cost next
        refine ⟨_,.node split head items.len items.get,
          .node (by rwa [←items.len]) label ok,?_⟩
        simp only [cost,perm_sum split,List.map_append,sumAppend]
        omega
    | _ => cases valid

end TreeThree.Upper

