import TreeThree.ExtraCapTree

/-! The surplus at a branching forest survives any number of initial
one-arm forest cuts.  No assumptions on the residual tree grammar are
needed beyond the existence of an affordable witness. -/
namespace TreeThree.ExtraCap
open TreeResearch Upper Trim

theorem trans {x y z} (e : Emb x y) (h : Emb y z) : Emb x z := by
  induction h generalizing x with
  | unit => exact e
  | left _ ih => cases e; exact .left (ih ‹_›)
  | right _ ih => cases e; exact .right (ih ‹_›)
  | pair _ _ a b => cases e; exact .pair (a ‹_›) (b ‹_›)
  | bag f inj _ ih =>
    cases e with
    | bag g mono good =>
      exact .bag (f ∘ g) (fun i j eq => mono i j (inj _ _ eq)) (fun i => ih _ (good i))
  | dive mem _ ih => exact .dive mem (ih e)
  | node _ f inj _ lab ih =>
    cases e with
    | node l g mono good =>
      exact .node (lab l) (f ∘ g) (fun i j eq => mono i j (inj _ _ eq))
        (fun i => ih _ (good i))
    | dive mem sub =>
      obtain ⟨j,rfl⟩ := List.get_of_mem mem
      exact .dive (List.get_mem _ (f j)) (ih j sub)

theorem left (a b : Code) (n : Nat) :
    Trim.bound a n ≤ Trim.bound (.sum a b) n := by
  induction a using Trim.wf.induction generalizing n with
  | h a ih =>
    apply bound_le_iff.mpr
    refine ⟨Trim.base ..,?_⟩
    intro s mem
    have m : (.sum s.1 b,.sum s.2 .empty) ∈ cuts (.sum a b) n := by
      rw [cuts]
      exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,mem,rfl⟩))
    exact (ih s.1 ⟨n,s,mem,rfl⟩ _).trans (Trim.step m)

theorem treeShape {a slots n} {s : Split} (m : s ∈ cuts (.tree a slots) n) :
    ∃ b ys, s.1 = .tree b ys := by
  cases n with
  | zero => rw [cuts] at m; contradiction
  | succ n =>
    rw [cuts] at m
    obtain ⟨_,_,l⟩ := List.mem_flatMap.mp m
    obtain ⟨_,_,l⟩ := List.mem_flatMap.mp l
    obtain ⟨q,mem,rfl⟩ := List.mem_map.mp l
    rcases root_cases.mp mem with ⟨_,_,rfl⟩|⟨_,_,_,_,_,_,_,rfl⟩ <;> exact ⟨_,_,rfl⟩

/-- A one-arm move removes all arms above it. -/
theorem one {a slots x n}
    (ok : Valid (.tree a slots) x) (cheap : cost (.bag [x]) ≤ n) :
    ∃ b ys, Covers (.tree a slots) (.tree b ys) x ∧
      Trim.bound (.bag (.tree b ys)) (n+1) ≤ Trim.bound (.bag (.tree a slots)) n := by
  obtain ⟨vs,h,m⟩ := choose (p:=.tree a slots) (List.forall_mem_cons.mpr ⟨ok,by simp⟩)
    cheap (Nat.le_refl n)
  cases h with
  | @cons _ z _ _ hz tail =>
    cases tail
    obtain ⟨_,_,_,mem,_⟩ := Joint.cons_mem.mp m
    obtain ⟨b,ys,eq⟩ := treeShape mem
    have k : (bags [z],.bag (.tree a slots)) ∈ cuts (.bag (.tree a slots)) n := by
      rw [cuts]
      exact List.mem_map.mpr ⟨_,m,rfl⟩
    refine ⟨b,ys,?_,?_⟩ <;> rw [←eq]
    · exact hz.1
    exact (left _ (.prod z.2 .empty) _).trans (Trim.step k)

def single (x : Raw) := Raw.bag [x]

theorem never {a b} {xs : List Raw} (h : ¬ Emb (single a) (.bag xs)) (m : b∈xs) :
    ¬ Emb a b := by
  intro e
  classical
  exact h (Emb.bag_iff.mpr (Match.reorder .rfl (List.perm_cons_erase m) (.cons e (.nil ..))))

def retag (f : Raw → Raw) : Raw → Raw
  | .bag xs => .bag (xs.map f)
  | u => u

structure MapOK (p q : Code) (x : Raw) (f : Raw → Raw) (y : Raw) : Prop where
  valid : Valid q (f y)
  fee : cost (f y) ≤ cost y
  reflect : ∀ z, Valid p z → ¬ Emb x z → Emb (f y) (f z) → Emb y z

theorem code {p q x} (h : Covers p q x) :
    ∃ f : Raw → Raw, ∀ y, Valid p y → ¬ Emb x y → MapOK p q x f y := by
  classical
  obtain ⟨r,reflect,rep⟩ := h
  let f := fun y => if k : Valid p y ∧ ¬ Emb x y then (rep y k.1 k.2).choose else .unit
  have good (y) (v : Valid p y) (m : ¬ Emb x y) :
      r y (f y) ∧ Valid q (f y) ∧ cost (f y) ≤ cost y := by
    unfold f; rw [dif_pos ⟨v,m⟩]; exact (rep y v m).choose_spec
  refine ⟨f,fun y v m => ?_⟩
  obtain ⟨a,b,c⟩ := good y v m
  exact ⟨b,c,fun z hz no => reflect a (good z hz no).1⟩

theorem recode {p q x f} (h : ∀ y, Valid p y → ¬ Emb x y → MapOK p q x f y)
    (y) (v : Valid (.bag p) y) (m : ¬ Emb (single x) y) :
    MapOK (.bag p) (.bag q) (single x) (retag f) y := by
  cases v with
  | @bag _ ys all =>
    have ok (y) (k : y∈ys) := h y (all y k) (never m k)
    constructor
    · apply Valid.bag
      intro z hz
      obtain ⟨y,k,rfl⟩ := List.mem_map.mp hz
      exact (ok y k).valid
    · simp only [retag,cost,List.map_map]
      clear all m
      induction ys with
      | nil => exact Nat.le_refl _
      | cons y ys ih =>
        simp only [List.map_cons,List.sum_cons,Function.comp_apply]
        exact Nat.add_le_add (by have := (ok y (.head _)).fee; omega)
          (ih (fun z k => ok z (.tail _ k)))
    · intro z vz mz e
      cases vz with
      | @bag _ zs good =>
        obtain ⟨g,inj,sub⟩ := Emb.bag_iff.mp e
        let i := Fin.cast (List.length_map (f:=f) (as:=ys)).symm
        let j := Fin.cast (List.length_map (f:=f) (as:=zs))
        refine Emb.bag_iff.mpr ⟨j ∘ g ∘ i,?_,?_⟩
        · intro u v eq
          have t := congrArg Fin.val eq
          have q := inj (i u) (i v) (Fin.ext t)
          have t := congrArg Fin.val q
          exact Fin.ext t
        · intro u
          apply (ok _ (ys.get_mem u)).reflect _ (good _ (zs.get_mem _)) (never mz (zs.get_mem _))
          have k := sub (i u)
          simp only [List.get_eq_getElem,List.getElem_map] at k
          exact k

theorem relegal {p q x f n ys} (h : ∀ y, Valid p y → ¬ Emb x y → MapOK p q x f y)
    (ok : Legal Emb cost n ys)
    (adm : ∀ y∈ys, Valid p y ∧ ¬ Emb x y) :
    Legal Emb cost n (ys.map f) := by
  induction ys generalizing n with
  | nil => trivial
  | cons y ys ih =>
    have a := h _ (adm y (.head _)).1 (adm y (.head _)).2
    refine ⟨a.fee.trans ok.1,?_,ih ok.2.2 (fun z hz => adm z (.tail _ hz))⟩
    intro u hu e
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hu
    obtain ⟨v,m⟩ := adm z (.tail _ hz)
    exact ok.2.1 z hz (a.reflect _ v m e)

/-- The first arm of each marked move cannot enter the cheap witness
or any arm of a subsequent unmarked move. -/
def blocked (u w : Raw) (ys : List Raw) :=
  ¬ Emb u w ∧ ∀ v∈ys, Miss u v

def start (us : List Raw) (p t : Raw) (ps xs : List Raw) :=
  us.map single ++ .bag (p::t::ps) :: xs

theorem chain {a slots n w us p t ps xs ys}
    (vw : Valid (.tree a slots) w) (fee : cost w ≤ n+1)
    (ok : Legal Emb cost n (start us p t ps xs))
    (tail : Legal Emb cost (n+(start us p t ps xs).length+1) ys)
    (cross : ∀ b∈start us p t ps xs, ∀ c∈ys, ¬ Emb b c)
    (valid : ∀ b∈start us p t ps xs ++ ys, Valid (.bag (.tree a slots)) b)
    (guard : ∀ v∈p::us, blocked v w ys) :
    n + (start us p t ps xs).length + 1 + ys.length ≤ Trim.bound (.bag (.tree a slots)) n := by
  induction eqLen : us.length generalizing us a slots n w p t ps xs ys with
  | zero =>
    have emp := List.eq_nil_of_length_eq_zero eqLen
    subst us
    obtain ⟨no,all⟩ := guard p (.head _)
    have gift := forest (valid _ (.head _)) ok.1 vw fee (fun _ l r => no (trans l r))
    apply Nat.le_trans _ (jump gift (xs:=xs) (ys:=ys) ok.2.2
      (by simpa [start,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tail)
      (fun u m => cross u (.tail _ m)) (by
        intro u m
        refine ⟨valid _ (.tail _ m),?_⟩
        rcases List.mem_append.mp m with k|k
        · exact ok.2.1 u k
        exact cross _ (.head _) u k)
      (fun _ _ => trivial) all)
    simp [start,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  | succ l ih =>
    cases us with
    | nil => contradiction
    | cons x us =>
      let zs := start us p t ps xs
      change Legal Emb cost n (single x :: zs) at ok
      change ∀ b∈single x :: zs, ∀ c∈ys, ¬ Emb b c at cross
      change ∀ b∈(single x :: zs) ++ ys, Valid (.bag (.tree a slots)) b at valid
      have vx : Valid (.tree a slots) x := by
        cases valid _ (.head _) with
        | bag all => exact all _ (.head _)
      obtain ⟨b,cs,rep,cap⟩ := one vx ok.1
      obtain ⟨f,h⟩ := code rep
      have info (u) (m : u∈zs) := And.intro (valid u (.tail _ (List.mem_append_left _ m))) (ok.2.1 u m)
      have after (u) (m : u∈ys) := And.intro (valid u (.tail _ (List.mem_append_right _ m)))
        (cross _ (.head _) _ m)
      have eq : start (us.map f) (f p) (f t) (ps.map f) (xs.map (retag f)) =
          zs.map (retag f) := by
        simp [zs,start,List.map_map,Function.comp_def,single,retag]
      have fw := h w vw (guard x (.tail _ (.head _))).1
      have aim := ih (n:=n+1) (us:=us.map f) (p:=f p) (t:=f t) (ps:=ps.map f)
        (xs:=xs.map (retag f)) (ys:=ys.map (retag f)) fw.valid (by have := fw.fee; omega)
      rw [eq] at aim
      apply Nat.le_trans _ cap
      apply Nat.le_trans _ (aim (relegal (recode h) ok.2.2 info) ?_ ?_ ?_ ?_ (by rw [List.length_map]; exact Nat.succ.inj eqLen))
      · simp [zs,start]; omega
      · rw [List.length_map]
        apply relegal (recode h) _ after
        simpa [zs,start,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tail
      · intro u m v k e
        obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
        obtain ⟨v,mv,rfl⟩ := List.mem_map.mp k
        exact cross u (.tail _ mu) v mv ((recode h _ (info u mu).1 (info u mu).2).reflect
          _ (after v mv).1 (after v mv).2 e)
      · intro u m
        rw [←List.map_append] at m
        obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
        rcases List.mem_append.mp mu with l|l
        · exact (recode h u (info u l).1 (info u l).2).valid
        exact (recode h u (after u l).1 (after u l).2).valid
      · intro u m
        rw [←List.map_cons] at m
        obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
        have seen : ∃ arms, Raw.bag arms ∈ zs ∧ u∈arms := by
          rcases List.mem_cons.mp mu with rfl|l
          · exact ⟨_,List.mem_append_right _ (.head _),.head _⟩
          · exact ⟨[u],List.mem_append_left _ (List.mem_map.mpr ⟨_,l,rfl⟩),.head _⟩
        obtain ⟨arms,k,ku⟩ := seen
        have fu : MapOK (.tree a slots) (.tree b cs) x f u := by
          obtain ⟨v,m⟩ := info _ k
          cases v with
          | bag all => exact h _ (all u ku) (never m ku)
        have old := guard u (by simp only [List.mem_cons] at mu ⊢; tauto)
        refine ⟨fun e => old.1 (fu.reflect _ vw (guard x (.tail _ (.head _))).1 e),?_⟩
        intro v m
        obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
        obtain ⟨vv,no⟩ := after v mv
        cases vv with
        | bag all =>
          intro z mz e
          obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mz
          exact old.2 _ mv z hz (fu.reflect _ (all _ hz) (never no hz) e)

#print axioms chain
end TreeThree.ExtraCap
