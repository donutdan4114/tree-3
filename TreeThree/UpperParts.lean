import TreeThree.UpperMatch

/-! Residual covers for constants, sums, products and multisets. -/
namespace TreeThree.Upper

theorem Covers.unit : Covers .unit .empty .unit := by
  refine ⟨fun _ _ => False, fun _ _ _ _ h => h.elim, ?_⟩
  intro x valid avoid
  cases valid
  exact (avoid .unit).elim

private inductive SumRel (r s : Raw → Raw → Prop) : Raw → Raw → Prop where
  | left {x y} (h : r x y) : SumRel r s (.left x) (.left y)
  | right {x y} (h : s x y) : SumRel r s (.right x) (.right y)

private theorem sum_reflect {r s} (l : Reflects r) (h : Reflects s) : Reflects (SumRel r s) := by
  intro x y u v a b e
  cases a <;> cases b
  · exact .left (l ‹_› ‹_› (Emb.left_iff.mp e))
  · exact (Emb.no_lr e).elim
  · exact (Emb.no_rl e).elim
  · exact .right (h ‹_› ‹_› (Emb.right_iff.mp e))

private theorem eq_reflect : Reflects Eq := by
  rintro _ _ _ _ rfl rfl e
  exact e

theorem Covers.sumLeft {a b c x} (h : Covers a c x) :
    Covers (.sum a b) (.sum c b) (.left x) := by
  obtain ⟨r,inv,total⟩ := h
  refine ⟨SumRel r Eq,sum_reflect inv eq_reflect,?_⟩
  intro z valid avoid
  cases valid with
  | left h =>
    obtain ⟨y,hxy,vy,le⟩ := total _ h (fun e => avoid (.left e))
    exact ⟨_,.left hxy,.left vy,by simpa only [cost] using le⟩
  | right h => exact ⟨_,.right rfl,.right h,Nat.le_refl _⟩

theorem Covers.sumRight {a b c x} (h : Covers b c x) :
    Covers (.sum a b) (.sum a c) (.right x) := by
  obtain ⟨r,inv,total⟩ := h
  refine ⟨SumRel Eq r,sum_reflect eq_reflect inv,?_⟩
  intro z valid avoid
  cases valid with
  | left h => exact ⟨_,.left rfl,.left h,Nat.le_refl _⟩
  | right h =>
    obtain ⟨y,hxy,vy,le⟩ := total _ h (fun e => avoid (.right e))
    exact ⟨_,.right hxy,.right vy,by simpa only [cost] using le⟩

private inductive PairRel (r s : Raw → Raw → Prop) : Raw → Raw → Prop where
  | left {x y z} (h : r x z) : PairRel r s (.pair x y) (.left (.pair z y))
  | right {x y z} (h : s y z) : PairRel r s (.pair x y) (.right (.pair x z))

/-- During a first-successful-coordinate step, retain only a code
known to hold all possible matches of this one value. -/
def Keeps (a u : Code) (x : Raw) :=
  ∀ y, Valid a y → Emb x y → Valid u y

theorem Keeps.full {a x} : Keeps a a x := fun _ h _ => h

theorem Covers.guardedProd {a b c d u x y} (g : Keeps a u x) (l : Covers a c x) (h : Covers b d y) :
    Covers (.prod a b) (.sum (.prod c b) (.prod u d)) (.pair x y) := by
  obtain ⟨r,ri,rt⟩ := l
  obtain ⟨s,si,st⟩ := h
  refine ⟨PairRel r s,?_,?_⟩
  · intro _ _ _ _ m n e
    cases m <;> cases n
    · obtain ⟨u,v⟩ := Emb.pair_iff.mp (Emb.left_iff.mp e)
      exact .pair (ri ‹_› ‹_› u) v
    · exact (Emb.no_lr e).elim
    · exact (Emb.no_rl e).elim
    · obtain ⟨u,v⟩ := Emb.pair_iff.mp (Emb.right_iff.mp e)
      exact .pair u (si ‹_› ‹_› v)
  · intro z valid avoid
    cases valid with
    | @pair _ _ u v hu hv =>
      by_cases ok : Emb x u
      · obtain ⟨w,m,vw,le⟩ := st _ hv (fun bad => avoid (.pair ok bad))
        exact ⟨_,.right m,.right (.pair (g _ hu ok) vw),by simp only [cost]; omega⟩
      · obtain ⟨w,m,vw,le⟩ := rt _ hu ok
        exact ⟨_,.left m,.left (.pair vw hv),by simp only [cost]; omega⟩

theorem Covers.prod {a b c d x y} (l : Covers a c x) (h : Covers b d y) :
    Covers (.prod a b) (.sum (.prod c b) (.prod a d)) (.pair x y) :=
  guardedProd Keeps.full l h

private inductive BagRel (r s : Raw → Raw → Prop) : Raw → Raw → Prop where
  | miss {xs ys} (each : Across r xs ys) : BagRel r s (.bag xs) (.left (.bag ys))
  | found {xs a rest y} (split : xs.Perm (a::rest)) (tail : s (.bag rest) y) :
      BagRel r s (.bag xs) (.right (.pair a y))

theorem Covers.guardedBag {a b c u x xs} (g : Keeps a u x) (l : Covers a b x) (h : Covers (.bag a) c (.bag xs)) :
    Covers (.bag a) (.sum (.bag b) (.prod u c)) (.bag (x::xs)) := by
  classical
  obtain ⟨r,ri,rt⟩ := l
  obtain ⟨s,si,st⟩ := h
  refine ⟨BagRel r s,?_,?_⟩
  · intro _ _ _ _ m n e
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
  · intro z valid avoid
    cases valid with
    | @bag _ ys all =>
      by_cases hit : ∃ y ∈ ys, Emb x y
      · obtain ⟨y,hy,m⟩ := hit
        have p := List.perm_cons_erase hy
        have good : Valid (.bag a) (.bag (ys.erase y)) :=
          .bag (fun z hz => all z (p.mem_iff.mpr (List.mem_cons_of_mem _ hz)))
        have no : ¬Emb (.bag xs) (.bag (ys.erase y)) := fun e =>
          avoid (Emb.bag_iff.mpr (Match.reorder .rfl p (.cons m (Emb.bag_iff.mp e))))
        obtain ⟨w,rw_,vw,le⟩ := st _ good no
        refine ⟨_,.found p rw_,.right (.pair (g _ (all y hy) m) vw),?_⟩
        simp only [cost] at le ⊢
        rw [perm_sum p,List.map_cons,List.sum_cons]
        omega
      · let f (y : Raw) := max 1 (cost y)
        obtain ⟨zs,each,ok,le⟩ := Across.make (xs:=ys) (r:=r) (q:=b) f f (by
          intro y hy
          obtain ⟨w,m,vw,le⟩ := rt _ (all _ hy) (fun e => hit ⟨y,hy,e⟩)
          exact ⟨w,m,vw,by dsimp only [f]; omega⟩)
        exact ⟨_,.miss each,.left (.bag ok),by simpa only [cost] using le⟩

theorem Covers.bag {a xs vs} (all : Across (fun x v => Covers a v x) xs vs) :
    Covers (.bag a) (bagCover a vs) (.bag xs) := by
  induction all with
  | nil =>
    refine ⟨fun _ _ => False, fun _ _ _ _ h => h.elim,?_⟩
    intro z valid avoid
    cases valid
    exact (avoid (Emb.bag_iff.mpr (Match.nil ..))).elim
  | cons h _ ih => exact Covers.guardedBag Keeps.full h ih

end TreeThree.Upper

