import TreeThree.TrimCuts

/-! Every step of the restricted calculation corresponds to a step
of the shared-budget calculation. The relation propagates through nested
forests, including every finite arity of the hidden-child construction. -/
namespace TreeThree.Trim
open Upper

private theorem selfList {xs : List Code} (ih : ∀ x ∈ xs, Thin x x) : Across Thin xs xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs rest => exact .cons (ih x (.head _)) (rest (fun _ m => ih _ (.tail _ m)))

theorem Thin.self (p : Code) : Thin p p := by
  cases p with
  | empty => exact .empty
  | unit => exact .unit
  | sum a b => exact .sum (self a) (self b)
  | prod a b => exact .prod (self a) (self b)
  | bag a => exact .bag (self a)
  | tree a xs => exact .tree (self a) (selfList (fun c m => self c))
termination_by sizeOf p
decreasing_by
  all_goals simp_wf
  all_goals first | omega | have := List.sizeOf_lt_of_mem m; omega

abbrev Slots := Across Thin

private theorem fromIndex {xs ys : List Code} (len : xs.length = ys.length)
    (atI : ∀ i, i < xs.length → Thin (xs[i]?.getD .empty) (ys[i]?.getD .empty)) :
    Slots xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [Slots,Across.nil]
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      exact .cons (atI 0 (Nat.succ_pos _))
        (ih (Nat.succ.inj len) (fun i h => atI (i+1) (Nat.succ_lt_succ h)))

private theorem atIndex {xs ys : List Code} (h : Slots xs ys) (i : Nat) :
    Thin (xs[i]?.getD .empty) (ys[i]?.getD .empty) := by
  by_cases hi : i < xs.length
  · rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem (h.len ▸ hi : i < ys.length)]
    exact h.get ⟨i,hi⟩
  rw [List.getElem?_eq_none (Nat.le_of_not_gt hi)]
  exact .empty

private theorem filling {a b xs ys vs ws} (g : Thin a b) (old : Slots xs ys) (sub : Slots vs ws) :
    Slots (fill a xs vs) (fill b ys ws) := by
  refine fromIndex (by simp only [length_fill,old.len,sub.len]) ?_
  intro i hi
  rw [length_fill] at hi
  rw [get_fill a xs vs i hi,get_fill b ys ws i (by rwa [←old.len,←sub.len])]
  simp only [Option.getD_some,fillAt]
  have h := atIndex old i
  by_cases hv : i < vs.length
  · have hw : i < ws.length := by rwa [←sub.len]
    rw [List.getElem?_eq_getElem hv,List.getElem?_eq_getElem hw]
    exact .sum h (.prod g (.bag (sub.get ⟨i,hv⟩)))
  rw [List.getElem?_eq_none (Nat.le_of_not_gt hv),
    List.getElem?_eq_none (by rw [←sub.len]; omega : ws.length ≤ i)]
  exact h

private theorem separate {lo b hi ys} (h : Slots (lo ++ b :: hi) ys) :
    ∃ pre d post, ys = pre ++ d::post ∧ Slots lo pre ∧ Thin b d ∧ Slots hi post := by
  induction lo generalizing ys with
  | nil =>
    cases h with
    | cons g rest => exact ⟨[],_,_,rfl,.nil,g,rest⟩
  | cons x xs ih =>
    cases h with
    | cons g rest =>
      obtain ⟨pre,d,post,rfl,k,l,m⟩ := ih rest
      exact ⟨_::pre,d,post,rfl,.cons g k,l,m⟩

private theorem concat {as bs xs ys} (h : Slots as bs) (k : Slots xs ys) :
    Slots (as ++ xs) (bs ++ ys) := by
  induction h with
  | nil => exact k
  | cons g _ ih => exact .cons g ih

def Maps (a : Code) (s : Split) (v : Code) := Thin s.1 v ∧ Thin s.2 a

private theorem bagsThin {a vs ws} (h : Across (Maps a) vs ws) :
    Thin (bags vs) (bagCover a ws) := by
  induction h with
  | nil => exact .empty
  | @cons s v vs ws m _ ih =>
    cases s
    exact .sum (.bag m.1) (.prod m.2 ih)

private theorem onlyFirst {a vs ws} (h : Across (Maps a) vs ws) :
    Slots (vs.map Prod.fst) ws := by
  induction h with
  | nil => exact .nil
  | cons m _ ih => exact .cons m.1 ih

private theorem poolMap {a : Code} {f : Nat → List Split} {g : Nat → List Code} {n vs}
    (m : vs ∈ Joint.pool f n) (step : ∀ i, ∀ s ∈ f i, ∃ v ∈ g i, Maps a s v) :
    ∃ ws ∈ Joint.pool g n, Across (Maps a) vs ws := by
  induction vs generalizing n with
  | nil => exact ⟨[],Joint.nil_mem ..,.nil⟩
  | cons s vs ih =>
    obtain ⟨i,pos,le,h,rest⟩ := Joint.cons_mem.mp m
    obtain ⟨v,k,ok⟩ := step i s h
    obtain ⟨ws,mem,all⟩ := ih rest
    exact ⟨v::ws,Joint.cons_mem.mpr ⟨i,pos,le,k,mem⟩,.cons ok all⟩

private theorem rootMap {a b xs ys vs ws q} {f : Code → List Split} {g : Code → List Code}
    (root : Thin a b) (slots : Slots xs ys) (sub : Slots vs ws)
    (m : q ∈ roots a xs vs f)
    (step : ∀ {c d}, Thin c d → ∀ s ∈ f c, ∃ v ∈ g d, Maps d s v) :
    ∃ r ∈ Joint.roots b ys ws g, Thin q r := by
  rcases root_cases.mp m with ⟨s,ms,rfl⟩|⟨lo,c,hi,s,rfl,ar,ms,rfl⟩
  · obtain ⟨v,mv,h,k⟩ := step root s ms
    exact ⟨_,Joint.mem_roots.mpr (.inl ⟨v,mv,rfl⟩),.tree h (filling k slots sub)⟩
  · obtain ⟨pre,d,post,rfl,l,u,r⟩ := separate slots
    obtain ⟨v,mv,h,k⟩ := step u s ms
    have len := sub.len.symm.trans (ar.trans l.len)
    exact ⟨_,Joint.mem_roots.mpr (.inr ⟨pre,d,post,v,rfl,len,mv,rfl⟩),
      .tree root (concat (filling k l sub) (.cons h r))⟩

theorem project {p q : Code} {s : Split} {n : Nat} (rel : Thin p q) (m : s ∈ cuts p n) :
    ∃ v ∈ Joint.cuts q n, Maps q s v := by
  cases rel with
  | empty => rw [cuts] at m; contradiction
  | unit =>
    rw [cuts,List.mem_singleton] at m
    subst s
    rw [Joint.cuts]
    exact ⟨_,.head _,.empty,.unit⟩
  | @sum a b c d l r =>
    rw [cuts] at m
    rw [Joint.cuts]
    rcases List.mem_append.mp m with m|m
    · obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
      obtain ⟨x,mx,h,g⟩ := project l mz
      exact ⟨_,List.mem_append.mpr (.inl (List.mem_map_of_mem mx)),.sum h r,.sum g .empty⟩
    · obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
      obtain ⟨x,mx,h,g⟩ := project r mz
      exact ⟨_,List.mem_append.mpr (.inr (List.mem_map_of_mem mx)),.sum l h,.sum .empty g⟩
  | @prod a b c d l r =>
    rw [cuts] at m
    rw [Joint.cuts]
    obtain ⟨i,mi,m⟩ := List.mem_flatMap.mp m
    obtain ⟨x,mx,m⟩ := List.mem_flatMap.mp m
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
    obtain ⟨v,mv,h,g⟩ := project l mx
    obtain ⟨w,mw,k,j⟩ := project r my
    exact ⟨_,List.mem_flatMap.mpr ⟨i,mi,List.mem_flatMap.mpr ⟨v,mv,List.mem_map.mpr
      ⟨w,mw,rfl⟩⟩⟩,.sum (.prod h r) (.prod g k),.prod g j⟩
  | @bag a b h =>
    rw [cuts] at m
    rw [Joint.cuts]
    obtain ⟨vs,mem,rfl⟩ := List.mem_map.mp m
    obtain ⟨ws,mw,all⟩ := poolMap (a:=b) (g:=fun i => Joint.cuts b (min i n)) mem
      (fun _ _ mi => project h mi)
    exact ⟨_,List.mem_map.mpr ⟨ws,mw,rfl⟩,bagsThin all,.bag h⟩
  | @tree a b xs ys root slots =>
    cases n with
    | zero => rw [cuts] at m; contradiction
    | succ n =>
      rw [cuts] at m
      rw [Joint.cuts]
      obtain ⟨i,mi,m⟩ := List.mem_flatMap.mp m
      obtain ⟨vs,mem,m⟩ := List.mem_flatMap.mp m
      obtain ⟨r,mr,rfl⟩ := List.mem_map.mp m
      have h := Thin.tree root slots
      obtain ⟨ws,mw,all⟩ := poolMap (a:=.tree b ys)
        (g:=fun j => Joint.cuts (.tree b ys) (min j n)) mem (fun _ _ mj => project h mj)
      obtain ⟨w,kw,ok⟩ := rootMap (g:=fun c => Joint.cuts c (min i n))
        root slots (onlyFirst all) mr (fun u _ k => project u k)
      exact ⟨w,List.mem_flatMap.mpr ⟨i,mi,List.mem_flatMap.mpr ⟨ws,mw,kw⟩⟩,ok,h⟩
termination_by (n, sizeOf p)
decreasing_by
  all_goals subst p
  all_goals (simp_wf; omega)

#print axioms project
end TreeThree.Trim
