import TreeThree.TrimCuts

/-! A single cut is sufficient for all survivors of an affordable move.
The second component keeps every successful comparison, including those
used when a forest or a node fails only after its first few matches. -/
namespace TreeThree.Trim
open Upper
open Joint (pool nil_mem cons_mem)

def Sound (p : Code) (x : Raw) (z : Split) := Covers p z.1 x ∧ Keeps p z.2 x

private theorem keepL {a b c x} (h : Keeps a c x) :
    Keeps (.sum a b) (.sum c .empty) (.left x) := by
  intro y v e
  cases v with
  | left ok => exact .left (h _ ok (Emb.left_iff.mp e))
  | right => exact (Emb.no_lr e).elim

private theorem keepR {a b c x} (h : Keeps b c x) :
    Keeps (.sum a b) (.sum .empty c) (.right x) := by
  intro y v e
  cases v with
  | left => exact (Emb.no_rl e).elim
  | right ok => exact .right (h _ ok (Emb.right_iff.mp e))

private theorem keepP {a b c d x y} (h : Keeps a c x) (k : Keeps b d y) :
    Keeps (.prod a b) (.prod c d) (.pair x y) := by
  intro z v e
  cases v with
  | pair l r =>
    obtain ⟨f,g⟩ := Emb.pair_iff.mp e
    exact .pair (h _ l f) (k _ r g)

private theorem bag {a xs vs} (all : Across (Sound a) xs vs) :
    Covers (.bag a) (bags vs) (.bag xs) := by
  induction all with
  | nil =>
    exact Covers.bag (a:=a) (vs:=[]) .nil
  | @cons x z xs vs h _ ih =>
    cases z
    exact Covers.guardedBag h.2 h.1 ih

private theorem subs {a xs vs} (all : Across (Sound a) xs vs) :
    Across (fun x q => Covers a q x) xs (vs.map Prod.fst) := by
  induction all with
  | nil => exact .nil
  | cons h _ ih => exact .cons h.1 ih

private theorem assemble {p : Code} {xs : List Raw} {n cap : Nat} (f : Raw → Nat)
    (pos : ∀ x ∈ xs, 1 ≤ f x) (weigh : ∀ x ∈ xs, cost x ≤ f x)
    (cheap : (xs.map f).sum ≤ n) (le : n ≤ cap)
    (step : ∀ x ∈ xs, ∀ k, cost x ≤ k → ∃ q ∈ cuts p k, Sound p x q) :
    ∃ vs, Across (Sound p) xs vs ∧ vs ∈ pool (fun i => cuts p (min i cap)) n := by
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

private theorem chooseRoot {a slots t} {c : Split} {vs : List Code} {f : Code → List Split}
    (non : rootType a slots t ≠ .empty) (arity : t = none ∨ t = some vs.length)
    (label : c ∈ f (rootType a slots t)) :
    ∃ b ys, Code.tree b ys ∈ roots a slots vs f ∧ ChangesWith c.2 a slots t c.1 vs b ys := by
  rcases arity with rfl|rfl
  · exact ⟨_,_,root_cases.mpr (.inl ⟨c,label,rfl⟩),starGuard c.2 a c.1 slots vs⟩
  cases e : slots[vs.length]? with
  | none => exact (non (by simp [rootType,e])).elim
  | some b =>
    obtain ⟨lo,hi,rfl,same⟩ := locate e
    rw [←same,atSlot] at label
    have good := finiteGuard c.2 a b c.1 lo hi vs same.symm
    rw [same] at good
    exact ⟨_,_,root_cases.mpr (.inr ⟨lo,b,hi,c,rfl,same.symm,label,rfl⟩),good⟩

theorem descent {p : Code} {x : Raw} {n : Nat} (valid : Valid p x) (cheap : cost x ≤ n) :
    ∃ q ∈ cuts p n, Sound p x q := by
  induction valid generalizing n with
  | unit =>
    rw [cuts]
    exact ⟨_,.head _,.unit,Keeps.full⟩
  | left _ ih =>
    rw [cost] at cheap
    rw [cuts]
    obtain ⟨c,m,h,k⟩ := ih cheap
    exact ⟨_,List.mem_append.mpr (.inl (List.mem_map_of_mem m)),.sumLeft h,keepL k⟩
  | right _ ih =>
    rw [cost] at cheap
    rw [cuts]
    obtain ⟨c,m,h,k⟩ := ih cheap
    exact ⟨_,List.mem_append.mpr (.inr (List.mem_map_of_mem m)),.sumRight h,keepR k⟩
  | @pair a b x y _ _ left right =>
    rw [cost] at cheap
    rw [cuts]
    obtain ⟨c,mc,hc,kc⟩ := left (n:=min (cost x) n) (by omega)
    obtain ⟨d,md,hd,kd⟩ := right (n:=n-cost x) (by omega)
    exact ⟨_,List.mem_flatMap.mpr ⟨cost x,List.mem_range.mpr (by omega),
      List.mem_flatMap.mpr ⟨c,mc,List.mem_map.mpr ⟨d,md,rfl⟩⟩⟩,
      .guardedProd kc hc hd, keepP kc kd⟩
  | @bag a xs _ ih =>
    rw [cost] at cheap
    rw [cuts]
    obtain ⟨vs,h,mem⟩ := assemble (p:=a) (fun x => max 1 (cost x))
      (fun _ _ => Nat.le_max_left _ _) (fun _ _ => Nat.le_max_right _ _)
      cheap (Nat.le_refl n) (fun y hy _ => ih y hy)
    exact ⟨_,List.mem_map.mpr ⟨vs,mem,rfl⟩,bag h,Keeps.full⟩
  | @node a slots t x xs arity label all root children =>
    rw [cost] at cheap
    cases n with
    | zero => omega
    | succ n =>
      rw [cuts]
      obtain ⟨c,mc,hc,kc⟩ := root (n:=min (cost x) n) (by omega)
      obtain ⟨vs,h,mem⟩ := assemble (p:=.tree a slots) (xs:=xs) (n:=n-cost x)
        (cap:=n) cost (fun z hz => (all z hz).tree_pos) (fun _ _ => Nat.le_refl _)
        (by omega) (by omega) (fun z hz _ => children z hz)
      have non : rootType a slots t ≠ .empty := by
        intro e; rw [e] at label; cases label
      obtain ⟨b,ys,m,chg⟩ := chooseRoot (vs:=vs.map Prod.fst)
        (f:=fun b => cuts b (min (cost x) n)) non (by rwa [List.length_map,←h.len]) mc
      exact ⟨_,List.mem_flatMap.mpr ⟨cost x,List.mem_range.mpr (by omega),
        List.mem_flatMap.mpr ⟨vs,mem,List.mem_map.mpr ⟨_,m,rfl⟩⟩⟩,
        .guardedTree kc chg hc (subs h), Keeps.full⟩

#print axioms descent
end TreeThree.Trim
