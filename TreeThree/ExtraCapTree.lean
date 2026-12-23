import TreeThree.ExtraCap

/-! One surplus turn from a green branching root in a tree code with
one terminal class.  The reserved term is the second encoding of the
two-vertex green chain. -/
namespace TreeThree.ExtraCap
open TreeResearch Upper Trim

def green (xs : List Raw) := Raw.node none .unit xs

def pureRoot (p : Raw) (x : Raw) :=
  ∃ xs, x = green xs ∧ ∀ y∈xs, ¬ Emb p y

def marked (x : Raw) := ¬ Emb x (green [green []])

private def head (xs : List Raw) := Raw.right (.pair .unit (.bag xs))

private inductive Branch {m : Nat} (rs : Fin m → Raw → Raw → Prop) : Header where
  | old {x} : Branch rs (some 0) x [] (some 0) (.left x)
  | fresh {xs ys} (i : Fin m) (rep : Across (rs i) xs ys) :
      Branch rs none .unit xs (some i.val) (head ys)

private theorem branchReflect {m : Nat} {rs : Fin m → Raw → Raw → Prop}
    (each : ∀ i, Reflects (rs i)) : HeaderReflects (Branch rs) := by
  intro t x h u y s z k w l r e
  generalize eq : u = v at r
  cases l <;> cases r
  · exact ⟨rfl,Emb.left_iff.mp e,Match.nil ..⟩
  · exact (Emb.no_lr e).elim
  · exact (Emb.no_rl e).elim
  · rename_i i a _ j b
    have same : i = j := Fin.ext (Option.some.inj eq)
    subst j
    exact ⟨rfl,.unit,Across.lift a b
      (Emb.bag_iff.mp (Emb.pair_iff.mp (Emb.right_iff.mp e)).2)
      (fun _ _ _ _ _ _ h k => each i h k)⟩

private theorem sums (xs ys : List Nat) : (xs++ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [ih,Nat.add_assoc]

private theorem bagCost {a slots xs} (all : ∀ z∈xs, Valid (.tree a slots) z) :
    cost (.bag xs) = (xs.map cost).sum := by
  rw [cost]
  congr 1
  exact List.map_congr_left (fun z hz => Nat.max_eq_right (all z hz).tree_pos)

private def ghost := Raw.node (some 1) (head []) [.node (some 0) (head []) []]

private theorem fake {m : Nat} {rs : Fin m → Raw → Raw → Prop} (le : 2 ≤ m) :
    Lift (Branch rs) (green [green []]) ghost := by
  have a : Lift (Branch rs) (green []) (.node (some 0) (head []) []) :=
    .node (kept:=[]) .rfl (.fresh ⟨0,by omega⟩ .nil) rfl (fun i => i.elim0)
  exact .node (kept:=[green []]) .rfl (.fresh ⟨1,by omega⟩ .nil) rfl
    (fun i => by have e : i = ⟨0,by decide⟩ := Fin.ext (by change i.val = 0; have h : i.val < 1 := i.isLt; omega)
                 subst i; exact a)

private theorem fits {a v w vs} :
    Valid (.tree .empty (fill .unit [a] (v::w::vs))) ghost := by
  have h : Valid (.tree .empty (fill .unit [a] (v::w::vs)))
      (.node (some 0) (head []) []) := by
    refine .node (.inr rfl) ?_ (by simp)
    rw [rootType,get_fill_new (v:=v) (by rfl)]
    exact .right (.pair .unit (.bag (by simp)))
  refine .node (xs:=[.node (some 0) (head []) []]) (.inr rfl) ?_
    (List.forall_mem_cons.mpr ⟨h,by simp⟩)
  rw [rootType,get_fill_new (v:=w) (by rfl)]
  exact .right (.pair .unit (.bag (by simp)))

private theorem failed {xs ys : List Raw} {p : Raw}
    (bad : ¬ Match Emb (p::xs) ys) :
    ∃ (i : Fin (p::xs).length) (kept rest : List Raw), ys.Perm (kept ++ rest) ∧
      kept.length = i.val ∧ (∀ y ∈ rest, ¬ Emb ((p::xs).get i) y) ∧
      ((∀ y∈ys, ¬ Emb p y) → kept = []) := by
  by_cases h : ∀ y∈ys, ¬ Emb p y
  · exact ⟨⟨0,by simp⟩,[],ys,.rfl,rfl,h,fun _ => rfl⟩
  obtain ⟨i,k,r,s,l,t⟩ := Match.fail bad
  exact ⟨i,k,r,s,l,t,fun e => (h e).elim⟩

/-- The retained arms are chosen to be empty whenever the first
required arm cannot enter any target arm. -/
private theorem realize {a : Code} {p : Raw} {ps : List Raw} {vs : List Split}
    (h : Across (Sound (.tree .unit [a])) (p::ps) vs)
    (y : Raw) (v : Valid (.tree .unit [a]) y) (avoid : ¬ Emb (green (p::ps)) y) :
    let rs := fun i => (h.get i).1.choose
    let q := Code.tree .empty (fill .unit [a] (vs.map Prod.fst))
    ∃ u, Lift (Branch rs) y u ∧ Valid q u ∧ cost u ≤ cost y ∧
      (pureRoot p y → ¬ Emb ghost u) := by
  intro rs q
  induction eq : cost y using Nat.strongRecOn generalizing y with
  | ind n ih =>
    cases v with
    | @node _ _ t x ys arity label all =>
      cases t with
      | some j =>
        cases j with
        | succ j =>
          simp [rootType] at label
          cases label
        | zero =>
          have len : ys.length = 0 := by simp at arity; omega
          have en : ys = [] := List.eq_nil_of_length_eq_zero len
          subst ys
          refine ⟨.node (some 0) (.left x) [],.node (kept:=[]) .rfl .old rfl
            (fun i => i.elim0),.node (.inr rfl) ?_ (by simp),by rw [←eq]; simp [cost],?_⟩
          · have hv : 0 < (vs.map Prod.fst).length := by rw [List.length_map,←h.len]; simp
            rw [rootType,get_fill_new (List.getElem?_eq_getElem hv)]
            exact .left label
          · rintro ⟨xs,e,_⟩
            cases e
      | none =>
        change Valid .unit x at label
        cases label
        have fail : ¬ Match Emb (p::ps) ys :=
          fun m => avoid (Emb.node_iff.mpr (.inl ⟨rfl,.unit,m⟩))
        obtain ⟨i,kept,rest,split,len,none,first⟩ := failed fail
        let V := (vs.get (i.cast h.len)).1
        have next : ∀ z ∈ kept, Represents q (Lift (Branch rs)) z := by
          intro z mem
          have below := split.mem_iff.mpr (List.mem_append.mpr (Or.inl mem))
          have lt : cost z < n := by have := cost_member below; rw [cost] at eq; omega
          obtain ⟨u,b,c,d,_⟩ := ih _ lt z (all _ below) (fun e => avoid (.dive below e)) rfl
          exact ⟨u,b,c,d⟩
        obtain ⟨us,items,ok,le⟩ := Across.make cost cost next
        let fee (z : Raw) := max 1 (cost z)
        obtain ⟨zs,rep,good,small⟩ := Across.make (xs:=rest) (r:=rs i) (q:=V) cost fee (by
          intro z mem
          have val := all z (split.mem_iff.mpr (List.mem_append.mpr (Or.inr mem)))
          obtain ⟨w,rep,vw,cheap⟩ := (h.get i).1.choose_spec.2 _ val (none _ mem)
          have := val.tree_pos
          exact ⟨w,rep,vw,by dsimp only [fee]; omega⟩)
        refine ⟨.node (some i.val) (head zs) us,.node split (.fresh i rep) items.len items.get,
          .node (.inr (by rw [←items.len,len])) ?_ ok,?_,?_⟩
        · have at_i : (vs.map Prod.fst)[i.val]? = some V := by
            rw [List.getElem?_map,List.getElem?_eq_getElem (show i.val < vs.length from (i.cast h.len).isLt)]
            rfl
          rw [rootType,get_fill_new at_i]
          exact .right (.pair .unit (.bag good))
        · rw [←eq]
          simp only [head,cost,perm_sum split,List.map_append,sums]
          unfold fee at small
          omega
        · rintro ⟨ys',eq',no⟩ e
          cases eq'
          have noK := first no
          have empty : us = [] := List.eq_nil_of_length_eq_zero (by rw [←items.len,noK]; rfl)
          rw [empty,←len,noK] at e
          rcases Emb.node_iff.mp e with ⟨bad,_⟩|⟨z,hz,_⟩
          · cases bad
          · contradiction

theorem branching {a p t ps n}
    (v : Valid (.tree .unit [a]) (green (p::t::ps)))
    (cheap : cost (green (p::t::ps)) ≤ n) :
    Spare (.tree .unit [a]) (green (p::t::ps)) n (pureRoot p) marked := by
  simp only [green,cost] at cheap
  cases n with
  | zero => omega
  | succ n =>
    cases v with
    | node _ _ all =>
      obtain ⟨vs,h,m⟩ := choose (n:=n) all (by rw [bagCost all]; omega) (Nat.le_refl n)
      let q := Code.tree .empty (fill .unit [a] (vs.map Prod.fst))
      let rs := fun i => (h.get i).1.choose
      have inv := branchReflect (rs:=rs) (fun i => (h.get i).1.choose_spec.1)
      refine ⟨(q,.tree .unit [a]),?_,ghost,?_,?_,Lift (Branch rs),liftReflects inv,?_⟩
      · rw [cuts]
        apply List.mem_flatMap.mpr
        refine ⟨0,List.mem_range.mpr (by omega),List.mem_flatMap.mpr ⟨vs,m,
          List.mem_map.mpr ⟨q,root_cases.mpr (.inl ⟨(.empty,.unit),?_,rfl⟩),rfl⟩⟩⟩
        rw [cuts]; exact .head _
      · unfold q
        cases h with
        | cons _ tail =>
          cases tail with
          | cons => exact fits
      · simp [ghost,head,cost]
      intro y vy avoid
      obtain ⟨u,r,g,l,b⟩ := realize h y vy avoid
      exact ⟨u,r,g,l,fun no e => no (liftReflects inv r (fake (by simp)) e),b⟩

#print axioms branching
end TreeThree.ExtraCap
