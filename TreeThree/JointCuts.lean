import TreeThree.UpperDescent

/-!
Residual codes with a single budget shared across components.
For a multiset, every occurrence uses at least one unit. A root spends
one unit before the label and children split the remaining budget.
-/
namespace TreeThree.Joint
open TreeThree.Upper

/-- A forest may stop at any point. A nonempty one first spends i+1
units on its head, then uses the remaining budget on the tail. -/
def pool {α : Type} (f : Nat → List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => [] :: (List.range (n+1)).flatMap (fun i =>
      (f (i+1)).flatMap (fun c => (pool f (n+1-(i+1))).map (c :: ·)))
termination_by n => n
decreasing_by omega

/-- For fixed children only one finite tag can have the correct arity. -/
def roots (a : Code) (slots vs : List Code) (f : Code → List Code) : List Code :=
  (f a).map (fun c => .tree c (fill a slots vs)) ++
    match slots.drop vs.length with
    | [] => []
    | b::hi => (f b).map (fun c => .tree a (fill b (slots.take vs.length) vs ++ c::hi))

/-- The minima ensure that recursive arguments are visibly bounded
even before using membership in a range or in a forest. -/
def cuts : Code → Nat → List Code
  | .empty, _ => []
  | .unit, _ => [.empty]
  | .sum a b, n => (cuts a n).map (.sum · b) ++ (cuts b n).map (.sum a ·)
  | .prod a b, n => (List.range (n+1)).flatMap (fun i =>
      (cuts a (min i n)).flatMap (fun x =>
        (cuts b (n-i)).map (fun y => .sum (.prod x b) (.prod a y))))
  | .bag a, n => (pool (fun i => cuts a (min i n)) n).map (bagCover a)
  | .tree _ _, 0 => []
  | .tree a xs, n+1 => (List.range (n+1)).flatMap (fun i =>
      (pool (fun j => cuts (.tree a xs) (min j n)) (n-i)).flatMap (fun vs =>
        roots a xs vs (fun b => cuts b (min i n))))
termination_by p n => (n, sizeOf p)
decreasing_by all_goals simp_wf <;> omega

theorem nil_mem {α : Type} (f : Nat → List α) (n : Nat) : [] ∈ pool f n := by
  cases n <;> rw [pool] <;> exact .head _

theorem cons_mem {α : Type} {f : Nat → List α} {n : Nat} {v : α} {vs : List α} :
    v::vs ∈ pool f n ↔
      ∃ j, 0 < j ∧ j ≤ n ∧ v ∈ f j ∧ vs ∈ pool f (n-j) := by
  cases n with
  | zero => simp [pool]; intros; omega
  | succ n =>
    rw [pool]
    constructor
    · intro h
      have rest := (List.mem_cons.mp h).resolve_left (by simp)
      obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp rest
      obtain ⟨x,hx,tail⟩ := List.mem_flatMap.mp mem
      obtain ⟨ys,hy,eq⟩ := List.mem_map.mp tail
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      exact ⟨i+1,Nat.succ_pos _,List.mem_range.mp hi,hx,hy⟩
    · rintro ⟨j,pos,le,hv,tail⟩
      cases j with
      | zero => contradiction
      | succ i =>
        exact .tail _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr le,
          List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr ⟨vs,tail,rfl⟩⟩⟩)

private theorem poolInfo {f : Nat → List Code} {n : Nat} {vs : List Code}
    (mem : vs ∈ pool f n) : vs.length ≤ n ∧ ∀ v ∈ vs, ∃ i, v ∈ f i := by
  induction vs generalizing n with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨j,pos,le,h,rest⟩ := cons_mem.mp mem
    obtain ⟨len,all⟩ := ih rest
    exact ⟨by rw [List.length_cons]; omega,List.forall_mem_cons.mpr ⟨⟨j,h⟩,all⟩⟩

theorem pool_mono {f g : Nat → List Code} {n m : Nat} {vs : List Code}
    (mem : vs ∈ pool f n) (le : n ≤ m)
    (inc : ∀ i ≤ n, ∀ v ∈ f i, v ∈ g i) : vs ∈ pool g m := by
  induction vs generalizing n m with
  | nil => exact nil_mem ..
  | cons v vs ih =>
    obtain ⟨j,pos,bnd,h,rest⟩ := cons_mem.mp mem
    exact cons_mem.mpr ⟨j,pos,Nat.le_trans bnd le,inc j bnd _ h,
      ih rest (by omega) (fun i hi => inc i (by omega))⟩

theorem mem_roots {a q : Code} {xs vs : List Code} {f : Code → List Code} :
    q ∈ roots a xs vs f ↔
    (∃ c, c ∈ f a ∧ Code.tree c (fill a xs vs) = q) ∨
    (∃ lo b hi c, xs = lo ++ b::hi ∧ vs.length = lo.length ∧
      c ∈ f b ∧ Code.tree a (fill b lo vs ++ c::hi) = q) := by
  rw [roots,List.mem_append,List.mem_map]
  refine or_congr Iff.rfl ?_
  constructor
  · intro mem
    cases h : xs.drop vs.length with
    | nil => rw [h] at mem; contradiction
    | cons b hi =>
      rw [h] at mem
      obtain ⟨c,hc,eq⟩ := List.mem_map.mp mem
      have len := congrArg List.length h
      rw [List.length_drop,List.length_cons] at len
      exact ⟨xs.take vs.length,b,hi,c,by rw [←h,List.take_append_drop],
        by rw [List.length_take]; omega,hc,eq⟩
  · rintro ⟨lo,b,hi,c,rfl,arity,hc,rfl⟩
    rw [arity,List.drop_left,List.take_left]
    exact List.mem_map.mpr ⟨c,hc,rfl⟩

/-- Every jointly affordable cut occurs in the old family even when
we further enlarge the old budget. -/
theorem subsetTo {p q : Code} {n m : Nat} (mem : q ∈ cuts p n) (le : n ≤ m) :
    q ∈ R p m := by
  cases hp : p <;> rw [hp] at mem
  case empty => rw [cuts] at mem; contradiction
  case unit => rw [cuts] at mem; rwa [R]
  case sum a b =>
    rw [cuts] at mem
    rcases List.mem_append.mp mem with h|h
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
      exact mem_sumLeft (subsetTo hc le)
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
      exact mem_sumRight (subsetTo hc le)
  case prod a b =>
    rw [cuts] at mem
    obtain ⟨i,_,h⟩ := List.mem_flatMap.mp mem
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact mem_prod (subsetTo hx (by omega)) (subsetTo hy (by omega))
  case bag a =>
    rw [cuts] at mem
    obtain ⟨vs,h,rfl⟩ := List.mem_map.mp mem
    obtain ⟨len,all⟩ := poolInfo h
    apply mem_bag (Nat.le_trans len le)
    intro v hv
    obtain ⟨i,hi⟩ := all v hv
    exact subsetTo hi (by omega)
  case tree a xs =>
    cases hn : n <;> rw [hn] at mem
    case zero => rw [cuts] at mem; contradiction
    case succ n =>
      cases m with
      | zero => omega
      | succ m =>
        rw [cuts] at mem
        obtain ⟨i,_,h⟩ := List.mem_flatMap.mp mem
        obtain ⟨vs,hvs,h⟩ := List.mem_flatMap.mp h
        obtain ⟨len,all⟩ := poolInfo hvs
        have each : ∀ v ∈ vs, v ∈ R (.tree a xs) m := by
          intro v hv
          obtain ⟨j,hj⟩ := all v hv
          exact subsetTo hj (by omega)
        rcases mem_roots.mp h with ⟨c,hc,rfl⟩|⟨lo,b,hi,c,rfl,arity,hc,rfl⟩
        · exact mem_treeStar (subsetTo hc (by omega)) (by omega) each
        · exact mem_treeSlot (subsetTo hc (by omega)) (by omega) arity each
termination_by (n, sizeOf p)
decreasing_by
  all_goals try rw [hp]
  all_goals try rw [hn]
  all_goals simp_wf <;> omega

theorem subset {p q : Code} {n : Nat} (mem : q ∈ cuts p n) : q ∈ R p n :=
  subsetTo mem (Nat.le_refl _)

/-- Increasing the budget never removes a residual expression. -/
theorem mono {p q : Code} {n m : Nat} (mem : q ∈ cuts p n) (le : n ≤ m) :
    q ∈ cuts p m := by
  cases hp : p <;> rw [hp] at mem
  case empty => rw [cuts] at mem; contradiction
  case unit => rw [cuts] at mem; rwa [cuts]
  case sum a b =>
    rw [cuts] at mem ⊢
    rcases List.mem_append.mp mem with h|h
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
      exact List.mem_append.mpr (.inl (List.mem_map_of_mem (mono hc le)))
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
      exact List.mem_append.mpr (.inr (List.mem_map_of_mem (mono hc le)))
  case prod a b =>
    rw [cuts] at mem ⊢
    obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp mem
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp hi
    rw [show min i n = min i m by omega] at hx
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),
      List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,mono hy (by omega),rfl⟩⟩⟩
  case bag a =>
    rw [cuts] at mem ⊢
    obtain ⟨vs,h,rfl⟩ := List.mem_map.mp mem
    refine List.mem_map_of_mem (pool_mono h le ?_)
    intro i hi v hv
    rwa [show min i n = min i m by omega] at hv
  case tree a xs =>
    cases hn : n <;> rw [hn] at mem
    case zero => rw [cuts] at mem; contradiction
    case succ n =>
      cases m with
      | zero => omega
      | succ m =>
        rw [cuts] at mem ⊢
        obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp mem
        obtain ⟨vs,hvs,h⟩ := List.mem_flatMap.mp h
        have := List.mem_range.mp hi
        refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),
          List.mem_flatMap.mpr ⟨vs,pool_mono hvs (by omega) ?_,?_⟩⟩
        · intro j hj v hv
          rwa [show min j n = min j m by omega] at hv
        · rwa [show min i n = min i m by omega] at h
termination_by sizeOf p
decreasing_by all_goals rw [hp]; simp_wf; omega

#print axioms subset
#print axioms mono
end TreeThree.Joint
