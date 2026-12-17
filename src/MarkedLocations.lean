import MarkedSpines
namespace MarkedLocations
open NativeCharts (Form coords WellFormed)
abbrev Site := List Nat × Fin 3
def atNode (L k l e : Nat) : List Site :=
  (if L<k then [([],0)] else [])++
  (if L<l then [([],1)] else [])++
  (if L<e then [([],2)] else [])
def under (i : Nat) (s : Site) : Site := (i::s.1,s.2)
theorem underInj {i : Nat} {x y : Site} (eq : under i x=under i y) : x=y := by
  have a := congrArg (fun s : Site => s.1) eq
  have b := congrArg (fun s : Site => s.2) eq
  exact Prod.ext (List.cons.inj a).2 b
def forest (i : Nat) : List (List Site) → List Site
  | [] => []
  | a::as => a.map (under i)++forest (i+1) as
def hot (L : Nat) : Form → List Site
  | .node k l e kids => atNode L k l e++forest 0 (kids.map (hot L))
def Compatible (p q : Site) := p.2=0 ∧ q.2=0 ∧ (p.1 <+: q.1 ∨ q.1 <+: p.1)
def Conflict (p q : Site) := ¬Compatible p q

theorem inRoot {L k l e} {p : Site} : p∈atNode L k l e ↔
    (p=([],0) ∧ L<k) ∨ (p=([],1) ∧ L<l) ∨ (p=([],2) ∧ L<e) := by
  by_cases a : L<k <;> by_cases b : L<l <;> by_cases c : L<e <;>
    simp [atNode,a,b,c,or_assoc]

theorem rootCount (L k l e : Nat) :
    (atNode L k l e).length=(CombLevels.high L [k,l,e]).length := by
  by_cases a : L<k <;> by_cases b : L<l <;> by_cases c : L<e <;>
    simp [atNode,CombLevels.high,a,b,c]

theorem rootNodup (L k l e : Nat) : (atNode L k l e).Nodup := by
  by_cases a : L<k <;> by_cases b : L<l <;> by_cases c : L<e <;>
    simp [atNode,a,b,c] <;> decide

theorem forestCount (i : Nat) (ss : List (List Site)) :
    (forest i ss).length=(ss.map List.length).sum := by
  induction ss generalizing i with
  | nil => rfl
  | cons a as ih => simp [forest,ih]

theorem highAppend (L : Nat) (xs ys : List Nat) : CombLevels.high L (xs++ys)=CombLevels.high L xs++CombLevels.high L ys := by
  simp [CombLevels.high,List.filter_append]
theorem count (L : Nat) (f : Form) : (hot L f).length=(CombLevels.high L (coords f)).length := by
  cases f with
  | node k l e kids =>
    have h (cs : List Form) (sub : ∀g∈cs, (hot L g).length=(CombLevels.high L (coords g)).length) :
        ((cs.map (hot L)).map List.length).sum=(CombLevels.high L (cs.flatMap coords)).length := by
      induction cs with
      | nil => rfl
      | cons a as ih =>
        simp only [List.map_cons,List.sum_cons,List.flatMap_cons,highAppend,List.length_append]
        rw [sub a (by simp),ih (fun x hx => sub x (List.mem_cons_of_mem _ hx))]
    simp only [hot,coords,List.length_append,forestCount,rootCount,highAppend]
    rw [h kids (fun g _ => count L g)]
termination_by sizeOf f
decreasing_by have := List.sizeOf_lt_of_mem (by assumption); simp_wf; omega

theorem forestMem {i} {ss : List (List Site)} {p : Site} :
    p∈forest i ss ↔ ∃ j : Fin ss.length, ∃ q∈ss.get j, p=under (i+j.val) q := by
  induction ss generalizing i p with
  | nil => exact ⟨fun h => False.elim (by simp [forest] at h),fun ⟨j,_⟩ => j.elim0⟩
  | cons a as ih =>
    constructor
    · intro h
      rcases List.mem_append.mp h with m|n
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
        exact ⟨⟨0,by simp⟩,q,hq,by simp⟩
      · obtain ⟨j,q,hq,rfl⟩ := ih.mp n
        exact ⟨j.succ,q,hq,by simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]⟩
    · rintro ⟨j,q,hq,rfl⟩
      refine Fin.cases ?_ (fun ix => ?_) j hq
      · intro q0; exact List.mem_append_left _ (by simpa using (List.mem_map_of_mem (f:=under i) q0))
      · intro qj; apply List.mem_append_right; apply ih.mpr
        exact ⟨ix,q,qj,by simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]⟩

theorem inKid {L k l e kids i} {f : Form} {p : Site} (nth : kids[i]?=some f) (inside : p∈hot L f) :
    under i p∈hot L (.node k l e kids) := by
  rw [hot]; apply List.mem_append_right
  apply forestMem.mpr
  obtain ⟨h,eq⟩ := List.getElem?_eq_some_iff.mp nth
  exact ⟨⟨i,by simpa using h⟩,p,by simpa [eq] using inside,by simp⟩

theorem forestNodup (i : Nat) (ss : List (List Site)) (all : ∀ a∈ss, a.Nodup) : (forest i ss).Nodup := by
  induction ss generalizing i with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    apply List.pairwise_append.mpr
    refine ⟨List.Pairwise.map (under i) (by
      intro x y diff eq
      exact diff (underInj eq)) (all a (by simp)),
      ih _ (fun x hx => all x (List.mem_cons_of_mem _ hx)),?_⟩
    intro p hp q hq eq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨j,y,_,rfl⟩ := forestMem.mp hq
    have := (List.cons.inj (congrArg Prod.fst eq)).1
    omega

theorem nodup (L : Nat) (f : Form) : (hot L f).Nodup := by
  cases f with
  | node k l e kids =>
    rw [hot]
    apply List.pairwise_append.mpr
    refine ⟨rootNodup ..,forestNodup _ _ ?_,?_⟩
    · intro a ha; obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ha; exact nodup L g
    · intro x hx y hy eq
      have nil_ : x.1=[] := by rcases inRoot.mp hx with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> rfl
      obtain ⟨_,_,_,rfl⟩ := forestMem.mp hy
      rw [eq] at nil_; contradiction
termination_by sizeOf f
decreasing_by decreasing_tactic

#print axioms count
#print axioms nodup
end MarkedLocations
