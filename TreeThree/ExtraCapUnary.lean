import TreeThree.ExtraCapColour

/-! After a green unary root, each subsequent green move can pay for
its children as a bag. Terminal moves keep their old positions. -/
namespace TreeThree.ExtraCap
open TreeResearch Upper

abbrev bud (x : Raw) := green [x]
def strip (f : Raw → Raw) : Raw → Raw
  | .node none _ xs => .right (.bag (xs.map f))
  | .node (some _) x _ => .left x
  | x => x

theorem outside {x xs} (no : ¬ Emb (bud x) (green xs)) {y} (m : y ∈ xs) :
    ¬ Emb x y :=
  never (fun e => no (Emb.node_iff.mpr (.inl ⟨rfl,.unit,Emb.bag_iff.mp e⟩))) m

private theorem bagCost {a xs} (all : ∀ z∈xs, Valid (Lang a) z) :
    cost (.bag xs) = (xs.map cost).sum := by
  rw [cost]
  congr 1
  exact List.map_congr_left (fun z hz => Nat.max_eq_right (all z hz).tree_pos)

theorem stripping {a b slots x f}
    (h : ∀ z, Valid (Lang a) z → ¬ Emb x z → MapOK (Lang a) (.tree b slots) x f z)
    {y} (v : Valid (Lang a) y) (m : ¬ Emb (bud x) y) :
    Valid (TagTree a b slots) (strip f y) ∧ cost (strip f y) + 1 ≤ cost y ∧
      ∀ z, Valid (Lang a) z → ¬ Emb (bud x) z → Emb (strip f y) (strip f z) → Emb y z := by
  rcases root v with ⟨u,rfl,k⟩|⟨xs,rfl,all⟩
  · refine ⟨.left k,by simp [tip,strip,cost,Nat.add_comm],?_⟩
    intro z vz _ e
    rcases root vz with ⟨w,rfl,_⟩|⟨ys,rfl,_⟩
    · exact Emb.node_iff.mpr (.inl ⟨rfl,Emb.left_iff.mp e,Match.nil ..⟩)
    exact (Emb.no_lr e).elim
  have fail : ¬ Emb (single x) (.bag xs) :=
    fun e => m (Emb.node_iff.mpr (.inl ⟨rfl,.unit,Emb.bag_iff.mp e⟩))
  have p := recode h _ (.bag all) fail
  refine ⟨.right p.valid,?_,?_⟩
  · have le := p.fee
    rw [bagCost all,retag] at le
    simp only [green,strip,cost] at le ⊢
    omega
  intro z vz mz e
  rcases root vz with ⟨w,rfl,_⟩|⟨ys,rfl,g⟩
  · exact (Emb.no_rl e).elim
  have cmp := p.reflect _ (.bag g)
    (fun k => mz (Emb.node_iff.mpr (.inl ⟨rfl,.unit,Emb.bag_iff.mp k⟩))) (Emb.right_iff.mp e)
  exact Emb.node_iff.mpr (.inl ⟨rfl,.unit,Emb.bag_iff.mp cmp⟩)

private theorem budget {a b slots x f}
    (h : ∀ z, Valid (Lang a) z → ¬ Emb x z → MapOK (Lang a) (.tree b slots) x f z)
    {n zs} (ok : Legal Emb cost (n+1) zs)
    (adm : ∀ z∈zs, Valid (Lang a) z ∧ ¬ Emb (bud x) z) :
    Legal Emb cost n (zs.map (strip f)) := by
  induction zs generalizing n with
  | nil => trivial
  | cons z zs ih =>
    obtain ⟨_,sz,cmp⟩ := stripping h (adm z (.head _)).1 (adm z (.head _)).2
    refine ⟨by have := ok.1; omega,?_,ih ok.2.2 (fun u m => adm u (.tail _ m))⟩
    intro t m e
    obtain ⟨u,k,rfl⟩ := List.mem_map.mp m
    obtain ⟨v,no⟩ := adm u (.tail _ k)
    exact ok.2.1 u k (cmp _ v no e)

theorem leafValid : Valid U (green []) := .node (.inl rfl) Valid.unit (by simp)

private theorem safe {a b slots x f}
    (h : ∀ z, Valid (Lang a) z → ¬ Emb x z → MapOK (Lang a) (.tree b slots) x f z)
    (red : Red x) {ys : List Raw} (pure : ∀ y∈ys, Valid U y)
    {p ps} (v : Valid (Lang a) (green (p::ps))) (no : ¬ Emb (bud x) (green (p::ps)))
    (r : Red p) : admissible (f p) (f (green [])) (ys.map (strip f)) := by
  have vp : Valid (Lang a) p := by cases v with | node _ _ all => exact all p (.head _)
  have k := h p vp (outside no (.head _))
  refine ⟨fun e => separate r leafValid
    (k.reflect _ (clearLang leafValid a) (separate red leafValid) e),?_⟩
  intro u m
  obtain ⟨y,j,rfl⟩ := List.mem_map.mp m
  obtain ⟨xs,rfl,all⟩ := clear (pure y j)
  intro z mz e
  obtain ⟨w,mw,rfl⟩ := List.mem_map.mp mz
  have vw := all w mw
  exact separate r vw (k.reflect _ (clearLang vw a) (separate red vw) e)

theorem splitWide {xs : List Raw} (wide : ∃ z∈xs, Wide z) :
    ∃ us p t ps vs, xs = us ++ green (p::t::ps) :: vs ∧ ∀ z∈us, ¬ Wide z := by
  induction xs with
  | nil => simp at wide
  | cons z zs ih =>
    by_cases h : Wide z
    · obtain ⟨p,t,ps,rfl⟩ := h
      exact ⟨[],p,t,ps,zs,rfl,by simp⟩
    obtain ⟨u,m,k⟩ := wide
    obtain ⟨us,p,t,ps,vs,rfl,pre⟩ := ih ⟨u,(List.mem_cons.mp m).resolve_left
      (fun e => h (e ▸ k)),k⟩
    exact ⟨z::us,p,t,ps,vs,rfl,List.forall_mem_cons.mpr ⟨h,pre⟩⟩

theorem unary {a n x xs ys} (red : Red x) (vx : Valid (Lang a) x)
    (cheap : cost x ≤ n)
    (ok : Legal Emb cost (n+1+1) xs) (tail : Legal Emb cost (n+1+1+xs.length+1) ys)
    (all : ∀ y∈xs, Valid (Lang a) y ∧ ¬ Emb (bud x) y ∧ First y)
    (wide : ∃ z∈xs, Wide z)
    (pure : ∀ y∈ys, Valid U y) :
    n+1+1+xs.length+1+ys.length ≤ Trim.bound (Lang a) (n+1) := by
  obtain ⟨b,cs,rep,cap⟩ := rootOne vx cheap
  obtain ⟨f,h⟩ := code rep
  have w := h _ (clearLang leafValid a) (separate red leafValid)
  have fw : cost (f (green [])) ≤ n+1+1 := by
    have k := w.fee; simp [green,cost] at k ⊢; omega
  have av (y) (m : y ∈ ys) := And.intro (clearLang (pure y m) a)
    (separate (.green (xs:=[x]) (.head _) red) (pure y m))
  obtain ⟨us,p,t,ps,vs,rfl,early⟩ := splitWide wide
  let zs := us ++ green (p::t::ps) :: vs
  have before (y) (m : y ∈ zs) := And.intro (all y m).1 (all y m).2.1
  have eq : tagged (us.map (strip f)) (f p) (f t) (ps.map f) (vs.map (strip f)) =
      zs.map (strip f) := by simp [tagged,zs,green,strip]
  have lim := interleave (us:=us.map (strip f)) (p:=f p) (t:=f t) (ps:=ps.map f)
    (xs:=vs.map (strip f)) (ys:=ys.map (strip f)) (a:=a) (n:=n+1) w.valid fw
  rw [eq] at lim
  have pre := budget h ok before
  have post : Legal Emb cost (n+1+(zs.map (strip f)).length+1) (ys.map (strip f)) := by
    apply budget h _ av
    simpa [zs,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tail
  have cross : ∀ u∈zs.map (strip f), ∀ v∈ys.map (strip f), ¬ Emb u v := by
    intro u m v k e
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
    obtain ⟨v,kv,rfl⟩ := List.mem_map.mp k
    exact separate (all u mu).2.2.red (pure _ kv)
      ((stripping h (before _ mu).1 (before _ mu).2).2.2 _ (av _ kv).1 (av _ kv).2 e)
  have valid : ∀ y∈zs.map (strip f) ++ ys.map (strip f), Valid (TagTree a b cs) y := by
    intro y m
    rw [←List.map_append] at m
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    rcases List.mem_append.mp mz with m|m
    · exact (stripping h (before z m).1 (before z m).2).1
    exact (stripping h (av z m).1 (av z m).2).1
  have early' : ∀ u∈us.map (strip f), ready u (f (green [])) (ys.map (strip f)) := by
    intro u m
    obtain ⟨z,k,rfl⟩ := List.mem_map.mp m
    obtain ⟨v,no,first⟩ := all z (List.mem_append_left _ k)
    rcases first with ⟨c,rfl⟩|⟨q,qs,rfl,mark⟩
    · exact .inl ⟨c,rfl⟩
    cases qs with
    | nil => exact .inr ⟨f q,rfl,safe h red pure v no mark⟩
    | cons y zs => exact (early _ k ⟨q,y,zs,rfl⟩).elim
  obtain ⟨g,j,first⟩ := all _ (List.mem_append_right _ (.head _))
  have rp : Red p := by
    rcases first with ⟨c,bad⟩|⟨q,qs,e,r⟩
    · cases bad
    cases e; exact r
  have sub := lim pre post cross valid early' (safe h red pure g j rp)
  have le := sub.trans (eraseUnit ..)
  simp only [List.length_map,zs] at le
  unfold Lang
  omega

#print axioms unary
end TreeThree.ExtraCap
