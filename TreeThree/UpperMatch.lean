import TreeThree.UpperRaw

namespace TreeThree.Upper
namespace Match
variable {r : α → α → Prop} {xs ys zs us vs : List α}

theorem nil (r : α → α → Prop) (ys : List α) : Match r [] ys :=
  ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩

theorem cons {x y : α} (h : r x y) (m : Match r xs ys) :
    Match r (x::xs) (y::ys) := by
  obtain ⟨f,inj,sub⟩ := m
  let g : Fin (xs.length+1) → Fin (ys.length+1) := Fin.cases 0 (fun i => (f i).succ)
  refine ⟨g,?_,?_⟩
  · intro i j
    change Fin (xs.length+1) at i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [g]
    all_goals first | exact inj _ _ | intro eq; have hv := congrArg Fin.val eq; simp at hv
  · intro i
    change Fin (xs.length+1) at i
    cases i using Fin.cases with
    | zero => exact h
    | succ i => exact sub i

theorem append (l : Match r xs ys) (h : Match r us vs) :
    Match r (xs++us) (ys++vs) := by
  obtain ⟨f,fi,fr⟩ := l
  obtain ⟨g,gi,gr⟩ := h
  let t (i : Fin (xs++us).length) : Fin (ys++vs).length :=
    if lt : i.val < xs.length then ⟨(f ⟨i.val,lt⟩).val,by simp; omega⟩
    else
      let k : Fin us.length := ⟨i.val-xs.length, by have := i.isLt; simp only [List.length_append] at this; omega⟩
      ⟨ys.length + (g k).val,by simp⟩
  refine ⟨t,?_,?_⟩
  · intro i j eq
    have val := congrArg Fin.val eq
    unfold t at val
    split at val <;> split at val
    · have hv := congrArg Fin.val (fi _ _ (Fin.ext val))
      exact Fin.ext hv
    · dsimp only at val; omega
    · dsimp only at val; omega
    · dsimp only at val
      have diff := congrArg Fin.val (gi _ _ (Fin.ext (Nat.add_left_cancel val)))
      dsimp only at diff
      exact Fin.ext (by omega)
  · intro i
    dsimp only [t]
    split
    · rename_i lt
      simpa only [List.get_eq_getElem,List.getElem_append_left lt,List.getElem_append_left (f ⟨i.val,lt⟩).isLt]
        using fr ⟨i.val,lt⟩
    · rename_i ge
      have hi := i.isLt
      simp only [List.length_append] at hi
      have k : i.val - xs.length < us.length := by omega
      simpa only [List.get_eq_getElem,List.getElem_append_right (Nat.le_of_not_gt ge),
        List.getElem_append_right (Nat.le_add_right ys.length _),Nat.add_sub_cancel_left]
        using gr ⟨i.val-xs.length,k⟩

theorem comp {s t : α → α → Prop} (merge : ∀ {x y z}, r x y → s y z → t x z)
    (a : Match r xs ys) (b : Match s ys zs) : Match t xs zs := by
  obtain ⟨f,fi,fr⟩ := a
  obtain ⟨g,gi,gs⟩ := b
  exact ⟨g ∘ f,fun i j h => fi i j (gi _ _ h),fun i => merge (fr i) (gs _)⟩

theorem perm (p : xs.Perm ys) : Match Eq xs ys := by
  induction p with
  | nil => exact nil _ _
  | cons _ _ ih => exact cons rfl ih
  | swap a b xs =>
    let g : Fin (xs.length+2) → Fin (xs.length+2) :=
      Fin.cases 1 (Fin.cases 0 (fun i => i.succ.succ))
    have twice (i : Fin (xs.length+2)) : g (g i) = i := by
      cases i using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases <;> rfl
    refine ⟨g,fun i j h => (twice i).symm.trans ((congrArg g h).trans (twice j)),?_⟩
    intro i
    change Fin (xs.length+2) at i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases <;> rfl
  | trans _ _ a b => exact comp (fun u v => u.trans v) a b

theorem reorder (p : us.Perm xs) (q : vs.Perm ys) (h : Match r xs ys) : Match r us vs :=
  comp (fun u v => by subst_vars; exact v) (perm p)
    (comp (fun u v => by subst_vars; exact u) h (perm q.symm))

/-- If the whole matching fails, some required element has no available
match after removing an equal number of earlier requirements and targets. -/
theorem fail (bad : ¬ Match r xs ys) :
    ∃ (i : Fin xs.length) (kept rest : List α), ys.Perm (kept ++ rest) ∧
      kept.length = i.val ∧ ∀ y ∈ rest, ¬ r (xs.get i) y := by
  classical
  induction xs generalizing ys with
  | nil => exact (bad (nil ..)).elim
  | cons x xs ih =>
    by_cases h : ∃ y ∈ ys, r x y
    · obtain ⟨y,hy,xy⟩ := h
      have p := List.perm_cons_erase hy
      have impossible : ¬Match r xs (ys.erase y) :=
        fun m => bad (reorder .rfl p (cons xy m))
      obtain ⟨i,kept,rest,split,len,none⟩ := ih impossible
      exact ⟨i.succ,y::kept,rest,p.trans (split.cons _),by simp [len],none⟩
    · exact ⟨⟨0,by simp⟩,[],ys,.rfl,rfl,fun y hy z => h ⟨y,hy,z⟩⟩

end Match

theorem perm_sum {xs ys : List α} (p : xs.Perm ys) (f : α → Nat) :
    (xs.map f).sum = (ys.map f).sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp; omega
  | trans _ _ a b => exact a.trans b


inductive Across (r : α → β → Prop) : List α → List β → Prop where
  | nil : Across r [] []
  | cons {x y xs ys} (head : r x y) (tail : Across r xs ys) : Across r (x::xs) (y::ys)

namespace Across
variable {r : α → β → Prop} {xs : List α} {ys : List β}

theorem len (h : Across r xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem get (h : Across r xs ys) (i : Fin xs.length) :
    r (xs.get i) (ys.get (i.cast h.len)) := by
  induction h with
  | nil => exact i.elim0
  | @cons x y xs ys h t ih =>
    change Fin (xs.length+1) at i
    cases i using Fin.cases with
    | zero => exact h
    | succ i => exact ih i

theorem find (h : Across r xs ys) {y : β} (mem : y ∈ ys) : ∃ x ∈ xs, r x y := by
  induction h with
  | nil => contradiction
  | cons h t ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨_,by simp,h⟩
    · obtain ⟨x,hx,hxy⟩ := ih m
      exact ⟨x,List.mem_cons_of_mem _ hx,hxy⟩

theorem lift {xs ys us vs : List Raw} {r : Raw → Raw → Prop}
    (a : Across r xs us) (b : Across r ys vs) (e : Match Emb us vs)
    (reflect : ∀ x ∈ xs, ∀ y ∈ ys, ∀ u v, r x u → r y v → Emb u v → Emb x y) :
    Match Emb xs ys := by
  obtain ⟨f,inj,sub⟩ := e
  refine ⟨fun i => (f (i.cast a.len)).cast b.len.symm,?_,?_⟩
  · intro i j eq
    have hv := congrArg Fin.val eq
    have k := inj (i.cast a.len) (j.cast a.len) (Fin.ext hv)
    have v := congrArg Fin.val k
    exact Fin.ext v
  · intro i
    exact reflect _ (xs.get_mem i) _ (ys.get_mem _) _ _ (a.get i) (b.get _) (sub _)

theorem make {q : Code} {xs : List Raw} {r : Raw → Raw → Prop} (f g : Raw → Nat)
    (all : ∀ x ∈ xs, ∃ y, r x y ∧ Valid q y ∧ g y ≤ f x) :
    ∃ ys, Across r xs ys ∧ (∀ y ∈ ys, Valid q y) ∧ (ys.map g).sum ≤ (xs.map f).sum := by
  induction xs with
  | nil => exact ⟨[],.nil,by simp,Nat.le_refl _⟩
  | cons x xs ih =>
    obtain ⟨y,h,v,l⟩ := all x (by simp)
    obtain ⟨ys,t,valid,bound⟩ := ih (fun z hz => all z (List.mem_cons_of_mem _ hz))
    refine ⟨y::ys,.cons h t,?_,?_⟩
    · exact List.forall_mem_cons.mpr ⟨v,valid⟩
    · simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add l bound

end Across

end TreeThree.Upper

