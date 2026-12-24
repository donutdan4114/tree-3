import TreeThree.UpperGhost

/-! Both successful coordinates of the three-arm bag cut retain the
whole arm grammar. A block of ordered pairs can occupy these coordinates
before the actual suffix, if every first component misses every hit. -/
namespace TreeThree.UpperShift
open TreeResearch Upper ExtraCap Trim
open UpperGhost (avoids side)

def pack (w u : Raw) := Raw.right (.pair w (.right (.pair u (.left (.bag [])))))
def token (w u : Raw) := Raw.right (pack w u)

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

private theorem full {p slots n} {z : Split} (m : z ∈ cuts (.tree p slots) n) :
    z.2 = .tree p slots := by
  cases n with
  | zero => rw [cuts] at m; contradiction
  | succ j =>
    rw [cuts] at m
    obtain ⟨_,_,l⟩ := List.mem_flatMap.mp m
    obtain ⟨_,_,l⟩ := List.mem_flatMap.mp l
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp l
    rfl

def Gift (q b : Code) (x : Raw) (n : Nat)
    (tag : Raw → Raw → Raw) (safe : Raw → Raw → Prop) :=
  ∃ c∈cuts q n, (∀ w u, Valid b w → Valid b u → Valid c.1 (tag w u)) ∧
    ∃ r, Reflects r ∧ ∀ y, Valid q y → ¬ Emb x y →
      ∃ t, r y t ∧ Valid c.1 t ∧ cost t ≤ cost y ∧
        ∀ w u, safe w y → ¬ Emb (tag w u) t

theorem forest {a slots x y z n}
    (ok : Valid (.bag (.tree a slots)) (.bag [x,y,z]))
    (cheap : cost (.bag [x,y,z]) ≤ n) :
    Gift (.bag (.tree a slots)) (.tree a slots) (.bag [x,y,z]) n pack (avoids x) := by
  classical
  cases ok with
  | bag all =>
    obtain ⟨vs,h,mem⟩ := ExtraCap.choose all cheap (Nat.le_refl n)
    cases h with
    | @cons _ z₁ _ vs h tail =>
      obtain ⟨s,si,st⟩ := cover tail
      obtain ⟨r,ri,rt⟩ := h.1
      obtain ⟨i,_,_,m,t⟩ := Joint.cons_mem.mp mem
      refine ⟨(bags (z₁::vs),.bag (.tree a slots)),?_,?_,Rep r s,repReflect ri si,?_⟩
      · rw [cuts]
        exact List.mem_map.mpr ⟨_,mem,rfl⟩
      · intro w u vw vu
        cases tail with
        | @cons _ z₂ _ rest _ last =>
          obtain ⟨_,_,_,m₂,_⟩ := Joint.cons_mem.mp t
          have empty : Valid (bags rest) (.left (.bag [])) := by
            cases last with
            | cons => exact .left (.bag (by simp))
          exact .right (.pair ((full m).symm ▸ vw)
            (.right (.pair ((full m₂).symm ▸ vu) empty)))
      intro target valid avoid
      cases valid with
      | @bag _ ys gy =>
        by_cases hit : ∃ u∈ys, Emb x u
        · obtain ⟨u,hu,m⟩ := hit
          have p := List.perm_cons_erase hu
          have good : Valid (.bag (.tree a slots)) (.bag (ys.erase u)) :=
            .bag (fun b hb => gy b (p.mem_iff.mpr (List.mem_cons_of_mem _ hb)))
          have no : ¬ Emb (.bag [y,z]) (.bag (ys.erase u)) := fun e =>
            avoid (Emb.bag_iff.mpr (Match.reorder .rfl p (.cons m (Emb.bag_iff.mp e))))
          obtain ⟨v,rv,gv,le⟩ := st _ good no
          refine ⟨_,.found p rv,.right (.pair (h.2 _ (gy u hu) m) gv),?_,?_⟩
          · simp only [cost] at le ⊢
            rw [perm_sum p,List.map_cons,List.sum_cons]
            omega
          intro w u' bad e
          exact bad _ hu m (Emb.pair_iff.mp (Emb.right_iff.mp e)).1
        · let f (y : Raw) := max 1 (cost y)
          obtain ⟨zs,each,g,le⟩ := Across.make (xs:=ys) (r:=r) (q:=z₁.1) f f (by
            intro u hu
            obtain ⟨v,m,gv,le⟩ := rt _ (gy _ hu) (fun e => hit ⟨u,hu,e⟩)
            exact ⟨v,m,gv,by dsimp only [f]; omega⟩)
          exact ⟨_,.miss each,.left (.bag g),by simpa only [cost] using le,
            fun _ _ _ => Emb.no_rl⟩


private inductive Tag (r : Raw → Raw → Prop) : Raw → Raw → Prop where
  | left {x} : Tag r (.left x) (.left x)
  | right {x y} : r x y → Tag r (.right x) (.right y)

theorem grant {a b slots x y z n}
    (ok : Valid (.bag (.tree b slots)) (.bag [x,y,z]))
    (cheap : cost (.bag [x,y,z]) ≤ n) :
    Gift (TagTree a b slots) (.tree b slots) (.right (.bag [x,y,z])) n token (side x) := by
  obtain ⟨s,m,g,r,rf,rep⟩ := forest ok cheap
  refine ⟨(.sum a s.1,.sum .empty s.2),?_,fun w u h k => .right (g w u h k),Tag r,?_,?_⟩
  · unfold TagTree; rw [cuts]; exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,m,rfl⟩))
  · intro _ _ _ _ l k e
    cases l <;> cases k
    · exact e
    · exact (Emb.no_lr e).elim
    · exact (Emb.no_rl e).elim
    exact .right (rf ‹_› ‹_› (Emb.right_iff.mp e))
  intro y vy no
  cases vy with
  | left h => exact ⟨_,.left,.left h,Nat.le_refl _,fun _ _ _ => Emb.no_rl⟩
  | right h =>
    obtain ⟨z,g,k,l,u⟩ := rep _ h (fun e => no (.right e))
    exact ⟨_,.right g,.right k,by simpa [cost] using l,
      fun w v f e => u w v f (Emb.right_iff.mp e)⟩

#print axioms grant
end TreeThree.UpperShift
