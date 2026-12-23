import TreeThree.ExtraCapWrap

/-! Preserve terminal moves in a sum while removing unary moves in the bag. -/
namespace TreeThree.ExtraCap
open TreeResearch Upper Trim

private theorem erase {R : Code → Code → Prop}
    (step : ∀ {b c}, R b c → ∀ {n s}, s ∈ cuts b n → ∃ t∈cuts c n, R s.1 t.1)
    {a b c n} (h : R b c) :
    Trim.bound (.sum a b) n ≤ Trim.bound (.sum a c) n := by
  generalize eq : Code.sum a b = d
  induction d using Trim.wf.induction generalizing a b c n with
  | h d ih =>
    subst d
    apply bound_le_iff.mpr
    refine ⟨Trim.base ..,?_⟩
    intro s m
    have down := (show Step s.1 (.sum a b) from ⟨n,s,m,rfl⟩)
    rw [cuts] at m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨z,k,rfl⟩ := List.mem_map.mp m
      apply Nat.le_trans (ih _ down (n:=n+1) h rfl)
      apply Trim.step (s:=(.sum z.1 c,.sum z.2 .empty))
      rw [cuts]
      exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,k,rfl⟩))
    · obtain ⟨z,k,rfl⟩ := List.mem_map.mp m
      obtain ⟨t,m,g⟩ := step h k
      apply Nat.le_trans (ih _ down (n:=n+1) g rfl)
      apply Trim.step (s:=(.sum a t.1,.sum .empty t.2))
      rw [cuts]
      exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,m,rfl⟩))

theorem eraseRight (a b c n) :
    Trim.bound (.sum a b) n ≤ Trim.bound (.sum a (.sum b c)) n := by
  apply erase (R:=fun b q => q = .sum b c) _ rfl
  rintro b _ rfl n s m
  rw [cuts]
  exact ⟨_,List.mem_append.mpr (.inl (List.mem_map_of_mem m)),rfl⟩

inductive HasUnit : Code → Code → Prop where
  | start (b : Code) : HasUnit b (.prod .unit b)
  | more {b q} (c : Code) : HasUnit b q → HasUnit b (.sum c q)

theorem eraseUnit (a b n) :
    Trim.bound (.sum a b) n ≤ Trim.bound (.sum a (.prod .unit b)) n := by
  apply erase (R:=HasUnit) _ (.start b)
  intro b q h n s m
  induction h with
  | start =>
    rw [cuts]
    exact ⟨(.sum (.prod .empty b) (.prod .unit s.1),.prod .unit s.2),
      List.mem_flatMap.mpr ⟨0,List.mem_range.mpr (by omega),
        List.mem_flatMap.mpr ⟨(.empty,.unit),by rw [cuts]; exact .head _,
          List.mem_map.mpr ⟨s,m,rfl⟩⟩⟩,.more _ (.start _)⟩
  | more c _ ih =>
    obtain ⟨t,k,g⟩ := ih
    rw [cuts]
    exact ⟨_,List.mem_append.mpr (.inr (List.mem_map_of_mem k)),.more _ g⟩

def avoidRight (p : Raw) : Raw → Prop
  | .right y => Miss p y
  | _ => False

private inductive Tag (r : Raw → Raw → Prop) : Raw → Raw → Prop where
  | left {x} : Tag r (.left x) (.left x)
  | right {x y} : r x y → Tag r (.right x) (.right y)

theorem sumSpare {a b p x n} (free : Spare b x n (Miss p)) :
    Spare (.sum a b) (.right x) n (avoidRight p) := by
  obtain ⟨s,m,w,v,fee,r,rf,rep⟩ := free
  refine ⟨(.sum a s.1,.sum .empty s.2),?_,.right w,.right v,by simpa [cost] using fee,Tag r,?_,?_⟩
  · rw [cuts]; exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,m,rfl⟩))
  · intro _ _ _ _ l k e
    cases l <;> cases k
    · exact e
    · exact (Emb.no_lr e).elim
    · exact (Emb.no_rl e).elim
    exact .right (rf ‹_› ‹_› (Emb.right_iff.mp e))
  intro y vy no
  cases vy with
  | left h => exact ⟨_,.left,.left h,Nat.le_refl _,fun _ => Emb.no_lr,fun _ => Emb.no_rl⟩
  | right h =>
    obtain ⟨z,g,k,l,t,u⟩ := rep _ h (fun e => no (.right e))
    exact ⟨_,.right g,.right k,by simpa [cost] using l,fun _ e => t trivial (Emb.right_iff.mp e),
      fun f e => u f (Emb.right_iff.mp e)⟩

def both (l r : Raw → Raw) : Raw → Raw
  | .left x => .left (l x)
  | .right x => .right (r x)
  | x => x

def Side (p q : Code) (z : Raw) (tag : Raw → Raw) (f : Raw → Raw) :=
  ∀ y, Valid p y → ¬ Emb z (tag y) → Valid q (f y) ∧ cost (f y) ≤ cost y ∧
    ∀ t, Valid p t → ¬ Emb z (tag t) → Emb (f y) (f t) → Emb y t

private theorem mix {a b c d z l r} (left : Side a c z Raw.left l)
    (right : Side b d z Raw.right r) :
    ∀ y, Valid (.sum a b) y → ¬ Emb z y → MapOK (.sum a b) (.sum c d) z (both l r) y := by
  intro y v no
  cases v with
  | left h =>
    obtain ⟨g,e,i⟩ := left _ h no
    refine ⟨.left g,by simpa [both,cost] using e,?_⟩
    intro t vt nt m
    cases vt with
    | left k => exact .left (i _ k nt (Emb.left_iff.mp m))
    | right => exact (Emb.no_lr m).elim
  | right h =>
    obtain ⟨g,e,i⟩ := right _ h no
    refine ⟨.right g,by simpa [both,cost] using e,?_⟩
    intro t vt nt m
    cases vt with
    | left => exact (Emb.no_rl m).elim
    | right k => exact .right (i _ k nt (Emb.right_iff.mp m))

def admissible (u w : Raw) (ys : List Raw) :=
  ¬ Emb u w ∧ ∀ v∈ys, avoidRight u v

def TagTree (a b : Code) (slots : List Code) := Code.sum a (.bag (.tree b slots))

def ready (z w : Raw) (ys : List Raw) :=
  (∃ u, z = .left u) ∨ (∃ u, z = .right (single u) ∧ admissible u w ys)

private theorem advance {a b slots n z w ys}
    (vw : Valid (.tree b slots) w) (vz : Valid (TagTree a b slots) z)
    (cheap : cost z ≤ n) (h : ready z w ys) :
    ∃ a' b' slots' l f, Trim.bound (TagTree a' b' slots') (n+1) ≤
      Trim.bound (TagTree a b slots) n ∧
      Valid (.tree b' slots') (f w) ∧ cost (f w) ≤ cost w ∧
      (∀ y, Valid (TagTree a b slots) y → ¬ Emb z y →
        MapOK (TagTree a b slots) (TagTree a' b' slots') z (both l (retag f)) y) ∧
      (∀ u us, Valid (TagTree a b slots) (.right (.bag (u::us))) →
        ¬ Emb z (.right (.bag (u::us))) → admissible u w ys →
        (∀ y∈ys, Valid (TagTree a b slots) y ∧ ¬ Emb z y) →
        admissible (f u) (f w) (ys.map (both l (retag f)))) := by
  rcases h with ⟨t,rfl⟩|⟨t,rfl,nt⟩
  · cases vz with
    | left vt =>
      rw [cost] at cheap
      obtain ⟨s,m,rep,_⟩ := Trim.descent vt cheap
      obtain ⟨l,g⟩ := code rep
      refine ⟨s.1,b,slots,l,id,?_,vw,Nat.le_refl _,mix ?_ ?_,?_⟩
      · apply Trim.step (s:=(TagTree s.1 b slots,.sum s.2 .empty))
        unfold TagTree; rw [cuts]; exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,m,rfl⟩))
      · intro u h no
        have ok := g u h (fun e => no (.left e))
        exact ⟨ok.valid,ok.fee,fun v k nv => ok.reflect _ k (fun e => nv (.left e))⟩
      · intro u h _
        have eq (v : Raw) : retag id v = v := by cases v <;> simp [retag]
        simp only [eq]
        exact ⟨h,Nat.le_refl _,fun _ _ _ e => e⟩
      intro u us _ _ ad _
      refine ⟨ad.1,?_⟩
      intro v m
      obtain ⟨v,k,rfl⟩ := List.mem_map.mp m
      have t := ad.2 _ k
      cases v <;> simp [avoidRight,both,retag] at t ⊢
      rename_i v
      cases v <;> simp [retag] <;> exact t
  · have vt : Valid (.tree b slots) t := by
      cases vz with
      | right g => cases g with | bag all => exact all _ (.head _)
    rw [cost] at cheap
    obtain ⟨vs,h,m⟩ := choose (p:=.tree b slots) (xs:=[t])
      (List.forall_mem_cons.mpr ⟨vt,by simp⟩) cheap (Nat.le_refl n)
    cases h with
    | @cons _ s _ _ hs tail =>
      cases tail
      obtain ⟨_,_,_,k,_⟩ := Joint.cons_mem.mp m
      obtain ⟨b',cs,eq⟩ := treeShape k
      have rep : Covers (.tree b slots) (.tree b' cs) t := eq ▸ hs.1
      obtain ⟨f,hf⟩ := code rep
      have fw := hf w vw nt.1
      refine ⟨a,b',cs,id,f,?_,fw.valid,fw.fee,mix ?_ ?_,?_⟩
      · have mm : (bags [s],.bag (.tree b slots)) ∈ cuts (.bag (.tree b slots)) n := by
          rw [cuts]; exact List.mem_map.mpr ⟨_,m,rfl⟩
        unfold TagTree
        rw [←eq]
        apply Nat.le_trans (eraseRight _ _ (.prod s.2 .empty) _)
        apply Trim.step (s:=(.sum a (bags [s]),.sum .empty (.bag (.tree b slots))))
        rw [cuts]; exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,mm,rfl⟩))
      · exact fun _ v _ => ⟨v,Nat.le_refl _,fun _ _ _ e => e⟩
      · intro u h no
        have ok := recode hf u h (fun e => no (.right e))
        exact ⟨ok.valid,ok.fee,fun v k nv => ok.reflect _ k (fun e => nv (.right e))⟩
      intro u us v no ad all
      have fu : MapOK (.tree b slots) (.tree b' cs) t f u := by
        cases v with
        | right g =>
          cases g with
          | bag vals => exact hf _ (vals _ (.head _)) (never (fun e => no (.right e)) (.head _))
      refine ⟨fun e => ad.1 (fu.reflect _ vw nt.1 e),?_⟩
      intro v m
      obtain ⟨v,k,rfl⟩ := List.mem_map.mp m
      obtain ⟨vv,nv⟩ := all v k
      have av := ad.2 _ k
      cases vv with
      | left => contradiction
      | right g =>
        cases g with
        | bag vals =>
          intro y hy e
          obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
          exact av _ hu (fu.reflect _ (vals _ hu) (never (fun c => nv (.right c)) hu) e)


def tagged (us : List Raw) (p t : Raw) (ps xs : List Raw) :=
  us ++ .right (.bag (p::t::ps)) :: xs

/-- An interleaved run, in the original order.  Until the distinguished
branch, every move is either a terminal (left) or a blocked singleton
bag (right).  Subsequent moves before the extra turn are unrestricted. -/
theorem interleave {a b slots n w us p t ps xs ys}
    (vw : Valid (.tree b slots) w) (fee : cost w ≤ n+1)
    (ok : Legal Emb cost n (tagged us p t ps xs))
    (tail : Legal Emb cost (n+(tagged us p t ps xs).length+1) ys)
    (cross : ∀ u∈tagged us p t ps xs, ∀ v∈ys, ¬ Emb u v)
    (valid : ∀ u∈tagged us p t ps xs ++ ys, Valid (TagTree a b slots) u)
    (guard : ∀ u∈us, ready u w ys) (avoid : admissible p w ys) :
    n + (tagged us p t ps xs).length + 1 + ys.length ≤ Trim.bound (TagTree a b slots) n := by
  induction eqLen : us.length generalizing us a b slots n w p t ps xs ys with
  | zero =>
    have emp := List.eq_nil_of_length_eq_zero eqLen
    subst us
    obtain ⟨no,all⟩ := avoid
    have v : Valid (.bag (.tree b slots)) (.bag (p::t::ps)) := by
      cases valid _ (.head _) with
      | right h => exact h
    have cheap : cost (.bag (p::t::ps)) ≤ n := by
      have e : cost (.right (.bag (p::t::ps))) ≤ n := ok.1
      rwa [cost] at e
    have gift := sumSpare (a:=a) (forest v cheap vw fee (fun _ l r => no (trans l r)))
    apply Nat.le_trans _ (jump gift (xs:=xs) (ys:=ys) ok.2.2
      (by simpa [tagged,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tail)
      (fun u m => cross u (.tail _ m)) (by
        intro u m
        refine ⟨valid _ (.tail _ m),?_⟩
        rcases List.mem_append.mp m with k|k
        · exact ok.2.1 u k
        exact cross _ (.head _) u k)
      (fun _ _ => trivial) all)
    simp [tagged,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  | succ k ih =>
    cases us with
    | nil => contradiction
    | cons x us =>
      let zs := tagged us p t ps xs
      change Legal Emb cost n (x :: zs) at ok
      change ∀ u∈x::zs, ∀ v∈ys, ¬ Emb u v at cross
      change ∀ u∈(x::zs) ++ ys, Valid (TagTree a b slots) u at valid
      obtain ⟨a',b',cs,l,f,cap,fw,le,h,keep⟩ := advance vw (valid x (.head _)) ok.1 (guard x (.head _))
      let g := both l (retag f)
      have info (u) (m : u∈zs) := And.intro (valid u (.tail _ (List.mem_append_left _ m))) (ok.2.1 u m)
      have after (u) (m : u∈ys) := And.intro (valid u (.tail _ (List.mem_append_right _ m)))
        (cross _ (.head _) _ m)
      have eq : tagged (us.map g) (f p) (f t) (ps.map f) (xs.map g) = zs.map g := by
        simp [zs,tagged,g,both,retag]
      have aim := ih (n:=n+1) (us:=us.map g) (p:=f p) (t:=f t) (ps:=ps.map f)
        (xs:=xs.map g) (ys:=ys.map g) (a:=a') fw (by omega)
      rw [eq] at aim
      apply Nat.le_trans _ cap
      apply Nat.le_trans _ (aim (relegal h ok.2.2 info) ?_ ?_ ?_ ?_ ?_
        (by rw [List.length_map]; exact Nat.succ.inj eqLen))
      · simp [zs,tagged]; omega
      · rw [List.length_map]
        apply relegal h _ after
        simpa [zs,tagged,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tail
      · intro u m v j e
        obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
        obtain ⟨v,mv,rfl⟩ := List.mem_map.mp j
        exact cross u (.tail _ mu) v mv ((h _ (info u mu).1 (info u mu).2).reflect
          _ (after v mv).1 (after v mv).2 e)
      · intro u m
        rw [←List.map_append] at m
        obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
        rcases List.mem_append.mp mu with j|j
        · exact (h u (info u j).1 (info u j).2).valid
        exact (h u (after u j).1 (after u j).2).valid
      · intro u m
        obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
        obtain ⟨vv,nv⟩ := info v (List.mem_append_left _ mv)
        rcases guard v (.tail _ mv) with ⟨z,rfl⟩|⟨z,rfl,ad⟩
        · exact .inl ⟨l z,rfl⟩
        exact .inr ⟨f z,rfl,keep _ _ vv nv ad after⟩
      · obtain ⟨vv,nv⟩ := info _ (List.mem_append_right _ (.head _))
        exact keep _ _ vv nv avoid after

#print axioms eraseUnit
#print axioms sumSpare
#print axioms interleave
end TreeThree.ExtraCap
