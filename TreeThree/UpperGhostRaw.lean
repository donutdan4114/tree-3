import TreeThree.ExtraCapUnary

/-! The double unary cut forces every match for the distinguished terminal
in a surviving bag to be another terminal. Thus the green singleton
cannot enter a successful coordinate, even though the original blue
payload had green vertices before compression. -/
namespace TreeThree.UpperGhost
open TreeResearch Upper ExtraCap Trim

theorem hitIsTip {a c y} (v : Valid (Lang a) y)
    (no : ¬ Emb (bud (tip c)) y) (hit : Emb (tip c) y) :
    ∃ t, y = tip t := by
  rcases root v with ⟨t,rfl,_⟩|⟨ys,rfl,_⟩
  · exact ⟨t,rfl⟩
  rcases Emb.node_iff.mp hit with ⟨bad,_⟩|⟨u,m,e⟩
  · contradiction
  exact (outside no m e).elim

def avoids (p w : Raw) : Raw → Prop
  | .bag ys => ∀ y∈ys, Emb p y → ¬ Emb w y
  | _ => False

def side (p w : Raw) : Raw → Prop
  | .right y => avoids p w y
  | _ => True

theorem noGreenHit {a b slots f c Y} (xv : Valid a c)
    (h : ∀ z, Valid (Lang a) z → ¬ Emb (bud (tip c)) z →
      MapOK (Lang a) (.tree b slots) (bud (tip c)) f z)
    (v : Valid (Lang a) Y) (no : ¬ Emb (bud (bud (tip c))) Y) :
    side (f (tip c)) (f (green [])) (strip f Y) := by
  have zv : Valid (Lang a) (tip c) := .node (.inr rfl) xv (by simp)
  have zn : ¬ Emb (bud (tip c)) (tip c) := by
    intro e
    rcases Emb.node_iff.mp e with ⟨bad,_⟩|⟨_,bad,_⟩ <;> contradiction
  have gv := clearLang leafValid a
  have gn := separate (.green (xs:=[tip c]) (.head _) (.tip c)) leafValid
  rcases root v with ⟨t,rfl,_⟩|⟨ys,rfl,all⟩
  · trivial
  change ∀ y ∈ ys.map f, Emb (f (tip c)) y → ¬ Emb (f (green [])) y
  intro y m e t
  obtain ⟨u,k,rfl⟩ := List.mem_map.mp m
  have un := outside no k
  have hit := (h _ zv zn).reflect _ (all u k) un e
  have g := (h _ gv gn).reflect _ (all u k) un t
  obtain ⟨d,rfl⟩ := hitIsTip (all u k) un hit
  rcases Emb.node_iff.mp g with ⟨bad,_⟩|⟨_,bad,_⟩ <;> contradiction

#print axioms noGreenHit

private inductive Rep (r s : Raw → Raw → Prop) : Raw → Raw → Prop where
  | miss {xs ys} (each : Across r xs ys) : Rep r s (.bag xs) (.left (.bag ys))
  | found {xs a rest y} (split : xs.Perm (a::rest)) (tail : s (.bag rest) y) :
      Rep r s (.bag xs) (.right (.pair a y))

private theorem repReflect {r s} (ri : Reflects r) (si : Reflects s) :
    Reflects (Rep r s) := by
  intro _ _ _ _ m n e
  cases m <;> cases n
  · rename_i u _ _ v
    apply Emb.bag_iff.mpr
    exact Across.lift u v (Emb.bag_iff.mp (Emb.left_iff.mp e))
      (fun _ _ _ _ _ _ p q => ri p q)
  · exact (Emb.no_lr e).elim
  · exact (Emb.no_rl e).elim
  · rename_i p u _ _ _ _ q v
    obtain ⟨head,tail⟩ := Emb.pair_iff.mp (Emb.right_iff.mp e)
    exact Emb.bag_iff.mpr (Match.reorder p q
      (.cons head (Emb.bag_iff.mp (si u v tail))))

private theorem cover {a xs vs} (h : Across (Sound a) xs vs) :
    Covers (.bag a) (bags vs) (.bag xs) := by
  induction h with
  | nil => exact Covers.bag (a:=a) (vs:=[]) .nil
  | @cons x z xs vs h _ ih =>
    cases z
    exact Covers.guardedBag h.2 h.1 ih

/-- A successful first coordinate in the right branch may be any
tree in the surviving grammar. The artificial term uses w there.
The represented suffix may still contain matches for x, provided
each such match excludes w. -/
theorem forestNow {a slots x t xs n w}
    (ok : Valid (.bag (.tree a slots)) (.bag (x::t::xs)))
    (cheap : cost (.bag (x::t::xs)) ≤ n)
    (vw : Valid (.tree a slots) w) (fee : cost w ≤ n+1)
    (miss : ∀ y, Emb x y → ¬ Emb y w) :
    Spare (.bag (.tree a slots)) (.bag (x::t::xs)) n (avoids x w) := by
  classical
  cases ok with
  | bag all =>
    obtain ⟨vs,h,mem⟩ := ExtraCap.choose all cheap (Nat.le_refl n)
    cases h with
    | @cons _ z _ vs h tail =>
      obtain ⟨s,si,st⟩ := cover tail
      obtain ⟨r,ri,rt⟩ := h.1
      have eq : z.2 = .tree a slots := by
        obtain ⟨i,_,_,m,_⟩ := Joint.cons_mem.mp mem
        cases he : min i n with
        | zero => rw [he,cuts] at m; contradiction
        | succ j =>
          rw [he,cuts] at m
          obtain ⟨_,_,l⟩ := List.mem_flatMap.mp m
          obtain ⟨_,_,l⟩ := List.mem_flatMap.mp l
          obtain ⟨_,_,rfl⟩ := List.mem_map.mp l
          rfl
      have empty : Valid (bags vs) (.left (.bag [])) := by
        cases tail with
        | cons => exact .left (.bag (by simp))
      let tag := Raw.right (.pair w (.left (.bag [])))
      refine ⟨(bags (z::vs),.bag (.tree a slots)),?_,tag,?_,by simpa [tag,cost] using fee,
        Rep r s,repReflect ri si,?_⟩
      · rw [cuts]
        exact List.mem_map.mpr ⟨_,mem,rfl⟩
      · exact .right (.pair (eq.symm ▸ vw) empty)
      intro y valid avoid
      cases valid with
      | @bag _ ys gy =>
        by_cases hit : ∃ u∈ys, Emb x u
        · obtain ⟨u,hu,m⟩ := hit
          have p := List.perm_cons_erase hu
          have good : Valid (.bag (.tree a slots)) (.bag (ys.erase u)) :=
            .bag (fun b hb => gy b (p.mem_iff.mpr (List.mem_cons_of_mem _ hb)))
          have no : ¬ Emb (.bag (t::xs)) (.bag (ys.erase u)) := fun e =>
            avoid (Emb.bag_iff.mpr (Match.reorder .rfl p (.cons m (Emb.bag_iff.mp e))))
          obtain ⟨v,rv,gv,le⟩ := st _ good no
          refine ⟨_,.found p rv,.right (.pair (h.2 _ (gy u hu) m) gv),?_,?_,?_⟩
          · simp only [cost] at le ⊢
            rw [perm_sum p,List.map_cons,List.sum_cons]
            omega
          · intro _ e
            exact miss _ m (Emb.pair_iff.mp (Emb.right_iff.mp e)).1
          exact fun bad e => bad u hu m (Emb.pair_iff.mp (Emb.right_iff.mp e)).1
        · let f (y : Raw) := max 1 (cost y)
          obtain ⟨zs,each,g,le⟩ := Across.make (xs:=ys) (r:=r) (q:=z.1) f f (by
            intro u hu
            obtain ⟨v,m,gv,le⟩ := rt _ (gy _ hu) (fun e => hit ⟨u,hu,e⟩)
            exact ⟨v,m,gv,by dsimp only [f]; omega⟩)
          exact ⟨_,.miss each,.left (.bag g),by simpa only [cost] using le,
            fun _ => Emb.no_lr,fun _ => Emb.no_rl⟩

private inductive Tag (r : Raw → Raw → Prop) : Raw → Raw → Prop where
  | left {x} : Tag r (.left x) (.left x)
  | right {x y} : r x y → Tag r (.right x) (.right y)

theorem sumNow {a b p v x n} (free : Spare b x n (avoids p v)) :
    Spare (.sum a b) (.right x) n (side p v) := by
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

/-- Take the two indicated artificial cuts at turns six and seven.
The dummy move then funds the entire suffix from allowance nine. -/
theorem early {a c d e ys}
    (vc : Valid a c) (cx : cost (bud (tip c)) ≤ 5)
    (vs : Valid (Lang a) (green [tip c,d,e]))
    (fee : cost (green [tip c,d,e]) ≤ 7)
    (no : ¬ Emb (bud (bud (tip c))) (green [tip c,d,e]))
    (tail : Legal Emb cost 9 ys)
    (adm : ∀ T∈ys, Valid (Lang a) T ∧ ¬ Emb (bud (bud (tip c))) T ∧
      ¬ Emb (green [tip c,d,e]) T) :
    9 + ys.length ≤ Trim.bound (Lang a) 6 := by
  have tipOK : Valid (Lang a) (tip c) := .node (.inr rfl) vc (by simp)
  have tipNo : ¬ Emb (bud (tip c)) (tip c) := by
    intro h
    rcases Emb.node_iff.mp h with ⟨bad,_⟩|⟨_,bad,_⟩ <;> contradiction
  have start : Valid (Lang a) (bud (tip c)) :=
    .node (.inl rfl) .unit (List.forall_mem_cons.mpr ⟨tipOK,by simp⟩)
  obtain ⟨b,cs,rep,cap⟩ := rootOne start cx
  obtain ⟨f,h⟩ := code rep
  have gn := separate (.green (xs:=[tip c]) (.head _) (.tip c)) leafValid
  have g := h _ (clearLang leafValid a) gn
  obtain ⟨v,l,reflect⟩ := stripping h vs no
  let arm := Raw.bag [f (tip c), f d, f e]
  have av : Valid (.bag (.tree b cs)) arm := by
    change Valid (TagTree a b cs) (.right arm) at v
    cases v
    assumption
  have cheap : cost arm ≤ 6 := by
    change cost (.right arm) + 1 ≤ _ at l
    rw [cost] at l
    omega
  have miss : ¬ Emb (f (tip c)) (f (green [])) := fun u =>
    separate (.tip c) leafValid ((h _ tipOK tipNo).reflect _ (clearLang leafValid a) gn u)
  have gc : cost (f (green [])) ≤ 7 := by
    have le := g.fee
    exact le.trans (by simp [green,cost])
  have spare := sumNow (a:=a) (forestNow av cheap g.valid gc
    (fun _ u t => miss (trans u t)))
  have before : Legal Emb cost (6+1) [] := trivial
  have after : Legal Emb cost 8 (ys.map (strip f)) := by
    exact budget h tail (fun T k => ⟨(adm T k).1,(adm T k).2.1⟩)
  have bound := jump spare (xs:=[]) before after (by simp) (by
    intro y m
    obtain ⟨T,k,rfl⟩ := List.mem_map.mp m
    obtain ⟨a,b,c⟩ := adm T k
    exact ⟨(stripping h a b).1,fun sub => c (reflect T a b sub)⟩)
    (by simp) (by
      intro y m
      obtain ⟨T,k,rfl⟩ := List.mem_map.mp m
      exact noGreenHit vc h (adm _ k).1 (adm _ k).2.1)
  have le := bound.trans (eraseUnit ..)
  rw [List.length_map] at le
  change 8 + ys.length ≤ _ at le
  change Trim.bound _ 6 + 1 ≤ Trim.bound _ 6 at cap
  unfold Lang
  omega

#print axioms early

end TreeThree.UpperGhost
