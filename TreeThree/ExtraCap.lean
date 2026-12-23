import TreeThree.TrimBound

/-!
A strict upper-bound test.  A residual cut can have an affordable element
outside the upward closure of all represented moves.  Reserve it until a
chosen suffix, where it must also be outside the downward closure.
-/
namespace TreeThree.ExtraCap
open TreeResearch Upper Trim

/-- The cut can pay for one move before any suffix satisfying Q. -/
def Spare (p : Code) (x : Raw) (n : Nat) (Q : Raw → Prop) (P : Raw → Prop := fun _ => True) : Prop :=
  ∃ s ∈ cuts p n, ∃ z, Valid s.1 z ∧ cost z ≤ n+1 ∧
    ∃ r : Raw → Raw → Prop, Reflects r ∧
    ∀ y, Valid p y → ¬ Emb x y → ∃ u, r y u ∧ Valid s.1 u ∧ cost u ≤ cost y ∧
      (P y → ¬ Emb u z) ∧ (Q y → ¬ Emb z u)

private theorem insert {q : Code} {z : Raw} (vz : Valid q z)
    {r : Raw → Raw → Prop} (reflect : Reflects r)
    {P Q : Raw → Prop} {xs ys : List Raw} {n : Nat}
    (cheap : cost z ≤ n) (ok : Legal Emb cost n xs)
    (tail : Legal Emb cost (n+xs.length+1) ys)
    (cross : ∀ x∈xs, ∀ y∈ys, ¬ Emb x y)
    (rep : ∀ y∈xs++ys, ∃ u, r y u ∧ Valid q u ∧ cost u ≤ cost y ∧
      (P y → ¬ Emb u z) ∧ (Q y → ¬ Emb z u))
    (pre : ∀ x∈xs, P x) (all : ∀ y∈ys, Q y) :
    ∃ vs, Legal Emb cost n vs ∧ (∀ v∈vs, Valid q v) ∧
      vs.length = xs.length + 1 + ys.length ∧
      ∀ v∈vs, v = z ∨ ∃ x∈xs++ys, r x v := by
  induction xs generalizing n with
  | nil =>
    simp only [List.nil_append,List.length_nil,Nat.add_zero] at rep tail
    obtain ⟨ws,leg,good,len,seen⟩ := Upper.lift (q:=q) tail
      (r:=fun x v => r x v ∧ ¬ Emb z v)
      (fun _ _ _ _ a b => reflect a.1 b.1) (by
        intro x hx
        obtain ⟨v,h,g,l,_,no⟩ := rep x hx
        exact ⟨v,⟨h,no (all _ hx)⟩,g,l⟩)
    refine ⟨z::ws,⟨cheap,?_,leg⟩,List.forall_mem_cons.mpr ⟨vz,good⟩,by simp [len,Nat.add_comm],?_⟩
    · intro w hw
      obtain ⟨_,_,_,no⟩ := seen _ hw
      exact no
    intro v hv
    rcases List.mem_cons.mp hv with rfl|h
    · exact .inl rfl
    obtain ⟨x,k,l,_⟩ := seen v h
    exact .inr ⟨x,by simpa,l⟩
  | cons x xs ih =>
    obtain ⟨v,h,g,l,no,_⟩ := rep x (.head _)
    obtain ⟨ws,leg,good,len,seen⟩ := ih (n:=n+1) (by omega) ok.2.2
      (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tail)
      (fun y hy => cross y (.tail _ hy)) (fun y hy => rep y (.tail _ hy)) (fun y hy => pre y (.tail _ hy))
    refine ⟨v::ws,⟨l.trans ok.1,?_,leg⟩,List.forall_mem_cons.mpr ⟨g,good⟩,
      by simp only [List.length_cons,len]; omega,?_⟩
    · intro w hw e
      rcases seen w hw with rfl|⟨a,ha,b⟩
      · exact no (pre x (.head _)) e
      have m := reflect h b e
      rcases List.mem_append.mp ha with k|k
      · exact ok.2.1 _ k m
      exact cross x (.head _) _ k m
    intro w hw
    rcases List.mem_cons.mp hw with rfl|k
    · exact .inr ⟨x,.head _,h⟩
    rcases seen _ k with a|⟨y,b,c⟩
    · exact .inl a
    exact .inr ⟨y,.tail _ b,c⟩

/-- The suffix can start one turn later than the original budget allows. -/
theorem jump {p : Code} {x : Raw} {n : Nat} {P Q : Raw → Prop}
    (free : Spare p x n Q P) {xs ys : List Raw}
    (ok : Legal Emb cost (n+1) xs)
    (tail : Legal Emb cost (n+1+xs.length+1) ys)
    (cross : ∀ a∈xs, ∀ b∈ys, ¬ Emb a b)
    (adm : ∀ a∈xs++ys, Valid p a ∧ ¬ Emb x a)
    (pre : ∀ a∈xs, P a) (all : ∀ b∈ys, Q b) :
    n + 1 + xs.length + 1 + ys.length ≤ Trim.bound p n := by
  obtain ⟨s,mem,z,vz,cheap,r,reflect,rep⟩ := free
  obtain ⟨vs,leg,good,len,_⟩ := insert vz reflect cheap ok tail cross
    (fun y hy => rep y (adm y hy).1 (adm y hy).2) pre all
  have bound := (Trim.cap (p:=s.1) ⟨vs,leg,good,len⟩).trans (Trim.step mem)
  omega

/-- No target arm accepts the distinguished first source arm. -/
def Miss (x : Raw) : Raw → Prop
  | .bag ys => ∀ y ∈ ys, ¬ Emb x y
  | _ => False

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

theorem choose {p : Code} {xs : List Raw} {n cap : Nat}
    (ok : ∀ x∈xs, Valid p x)
    (cheap : cost (.bag xs) ≤ n) (le : n ≤ cap) :
    ∃ vs, Across (Sound p) xs vs ∧ vs ∈ Joint.pool (fun i => cuts p (min i cap)) n := by
  induction xs generalizing n with
  | nil => exact ⟨[],.nil,Joint.nil_mem ..⟩
  | cons x xs ih =>
    rw [cost,List.map_cons,List.sum_cons] at cheap
    let k := max 1 (cost x)
    have bound : k ≤ n := by unfold k; omega
    obtain ⟨q,mem,h⟩ := Trim.descent (n:=k) (ok x (.head _)) (Nat.le_max_right ..)
    obtain ⟨vs,covered,tail⟩ := ih (n:=n-k) (fun y hy => ok y (.tail _ hy))
      (by rw [cost]; unfold k; omega) (by omega)
    refine ⟨q::vs,.cons h covered,Joint.cons_mem.mpr ⟨k,Nat.le_max_left ..,bound,?_,tail⟩⟩
    rwa [Nat.min_eq_left (Nat.le_trans bound le)]

/-- A bag of at least two tree arms gains one turn whenever its first
arm has an affordable nonmatch w.  The suffix may contain arbitrary
bags, provided that no arm in them accepts that first arm. -/
theorem forest {a slots x t xs n w}
    (ok : Valid (.bag (.tree a slots)) (.bag (x::t::xs)))
    (cheap : cost (.bag (x::t::xs)) ≤ n)
    (vw : Valid (.tree a slots) w) (fee : cost w ≤ n+1)
    (miss : ∀ y, Emb x y → ¬ Emb y w) :
    Spare (.bag (.tree a slots)) (.bag (x::t::xs)) n (Miss x) := by
  classical
  cases ok with
  | bag all =>
    obtain ⟨vs,h,mem⟩ := choose all cheap (Nat.le_refl n)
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
          exact fun bad => (bad u hu m).elim
        · let f (y : Raw) := max 1 (cost y)
          obtain ⟨zs,each,g,le⟩ := Across.make (xs:=ys) (r:=r) (q:=z.1) f f (by
            intro u hu
            obtain ⟨v,m,gv,le⟩ := rt _ (gy _ hu) (fun e => hit ⟨u,hu,e⟩)
            exact ⟨v,m,gv,by dsimp only [f]; omega⟩)
          exact ⟨_,.miss each,.left (.bag g),by simpa only [cost] using le,
            fun _ => Emb.no_lr,fun _ => Emb.no_rl⟩

#print axioms jump
#print axioms forest
end TreeThree.ExtraCap
