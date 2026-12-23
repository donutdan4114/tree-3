import TreeThree.JointCuts

/-! A single allocation suffices for all survivors of an affordable move.
Root labels and product components can cost zero. Each occurrence in
a multiset or forest consumes a positive part of the shared allowance. -/
namespace TreeThree.Joint
open TreeThree.Upper

private theorem assemble {p : Code} {xs : List Raw} {n cap : Nat} (f : Raw → Nat)
    (pos : ∀ x ∈ xs, 1 ≤ f x) (weigh : ∀ x ∈ xs, cost x ≤ f x)
    (cheap : (xs.map f).sum ≤ n) (le : n ≤ cap)
    (step : ∀ x ∈ xs, ∀ k, cost x ≤ k → ∃ q ∈ cuts p k, Covers p q x) :
    ∃ vs, Across (fun x q => Covers p q x) xs vs ∧
      vs ∈ pool (fun i => cuts p (min i cap)) n := by
  induction xs generalizing n with
  | nil => exact ⟨[],.nil,nil_mem ..⟩
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons] at cheap
    have bound : f x ≤ n := by omega
    obtain ⟨q,mem,h⟩ := step x (.head _) (f x) (weigh x (.head _))
    obtain ⟨vs,covered,tail⟩ := ih (n:=n-f x)
      (fun y hy => pos y (.tail _ hy)) (fun y hy => weigh y (.tail _ hy))
      (by omega) (by omega) (fun y hy => step y (.tail _ hy))
    refine ⟨q::vs,.cons h covered,cons_mem.mpr ⟨f x,pos x (.head _),bound,?_,tail⟩⟩
    rwa [Nat.min_eq_left (Nat.le_trans bound le)]

private theorem chooseRoot {a slots t c} {vs : List Code} {f : Code → List Code}
    (non : rootType a slots t ≠ .empty) (arity : t = none ∨ t = some vs.length)
    (label : c ∈ f (rootType a slots t)) :
    ∃ b ys, Code.tree b ys ∈ roots a slots vs f ∧ Changes a slots t c vs b ys := by
  rcases arity with rfl|rfl
  · exact ⟨_,_,mem_roots.mpr (.inl ⟨c,label,rfl⟩),starChange a c slots vs⟩
  cases e : slots[vs.length]? with
  | none => exact (non (by simp [rootType,e])).elim
  | some b =>
    obtain ⟨lo,hi,rfl,same⟩ := locate e
    rw [←same,atSlot] at label
    have good := finiteChange a b c lo hi vs same.symm
    rw [same] at good
    exact ⟨_,_,mem_roots.mpr (.inr ⟨lo,b,hi,c,rfl,same.symm,label,rfl⟩),good⟩

theorem descent {p : Code} {x : Raw} {n : Nat} (valid : Valid p x) (cheap : cost x ≤ n) :
    ∃ q ∈ cuts p n, Covers p q x := by
  induction valid generalizing n with
  | unit =>
    rw [cuts]
    exact ⟨_,.head _,.unit⟩
  | left _ ih =>
    rw [cost] at cheap
    rw [cuts]
    obtain ⟨c,m,h⟩ := ih cheap
    exact ⟨_,List.mem_append.mpr (.inl (List.mem_map_of_mem m)),.sumLeft h⟩
  | right _ ih =>
    rw [cost] at cheap
    rw [cuts]
    obtain ⟨c,m,h⟩ := ih cheap
    exact ⟨_,List.mem_append.mpr (.inr (List.mem_map_of_mem m)),.sumRight h⟩
  | @pair a b x y _ _ left right =>
    rw [cost] at cheap
    rw [cuts]
    obtain ⟨c,mc,hc⟩ := left (n:=min (cost x) n) (by omega)
    obtain ⟨d,md,hd⟩ := right (n:=n-cost x) (by omega)
    exact ⟨_,List.mem_flatMap.mpr ⟨cost x,List.mem_range.mpr (by omega),
      List.mem_flatMap.mpr ⟨c,mc,List.mem_map.mpr ⟨d,md,rfl⟩⟩⟩,.prod hc hd⟩
  | @bag a xs _ ih =>
    rw [cost] at cheap
    rw [cuts]
    obtain ⟨vs,h,mem⟩ := assemble (p:=a) (fun x => max 1 (cost x))
      (fun _ _ => Nat.le_max_left _ _) (fun _ _ => Nat.le_max_right _ _)
      cheap (Nat.le_refl n) (fun y hy _ => ih y hy)
    exact ⟨_,List.mem_map.mpr ⟨vs,mem,rfl⟩,.bag h⟩
  | @node a slots t x xs arity label all root children =>
    rw [cost] at cheap
    cases n with
    | zero => omega
    | succ n =>
      rw [cuts]
      obtain ⟨c,mc,hc⟩ := root (n:=min (cost x) n) (by omega)
      obtain ⟨vs,h,mem⟩ := assemble (p:=.tree a slots) (xs:=xs) (n:=n-cost x)
        (cap:=n) cost (fun z hz => (all z hz).tree_pos) (fun _ _ => Nat.le_refl _)
        (by omega) (by omega) (fun z hz _ => children z hz)
      have non : rootType a slots t ≠ .empty := by
        intro e; rw [e] at label; cases label
      obtain ⟨b,ys,m,chg⟩ := chooseRoot (vs:=vs) (f:=fun b => cuts b (min (cost x) n))
        non (by rwa [←h.len]) mc
      exact ⟨_,List.mem_flatMap.mpr ⟨cost x,List.mem_range.mpr (by omega),
        List.mem_flatMap.mpr ⟨vs,mem,m⟩⟩,.tree chg hc h⟩

#print axioms descent
end TreeThree.Joint
