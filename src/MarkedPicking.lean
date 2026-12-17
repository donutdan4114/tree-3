import MarkedAnnotation
namespace MarkedPicking
open MarkedLocations MarkedSelection MarkedAnnotation MarkedConflict
open NativeCharts (Form)

theorem silent {a : Pick} (off : busy a=false) : occupied a=[] := by
  have e : labels a=[] := by simpa [busy] using off
  apply List.length_eq_zero_iff.mp; rw [commonLength,e]; rfl

theorem quietKids (i : Nat) (ks : List Pick) (all : ∀g∈ks, busy g=false) :
    forest i (ks.map occupied)=[] := by
  induction ks generalizing i with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons,forest,silent (all a List.mem_cons_self),List.map_nil,List.nil_append]
    exact ih _ (fun g hg => all g (List.mem_cons_of_mem _ hg))

theorem wrap {i} {p q : Site} (h : Compatible p q) : Compatible (under i p) (under i q) := by
  exact ⟨h.1,h.2.1,h.2.2.elim (fun u => Or.inl (List.cons_prefix_cons.mpr ⟨rfl,u⟩))
    (fun u => Or.inr (List.cons_prefix_cons.mpr ⟨rfl,u⟩))⟩

theorem siblings (i : Nat) (ks : List Pick) (one : (ks.filter busy).length≤1)
    (all : ∀p∈ks, Aligned (occupied p)) : Aligned (forest i (ks.map occupied)) := by
  induction ks generalizing i with
  | nil => intro p hp; contradiction
  | cons a as ih =>
    cases mark : busy a with
    | false =>
      simp only [List.map_cons,forest,silent mark,List.map_nil,List.nil_append]
      exact ih _ (by simpa [mark] using one) (fun p hp => all p (List.mem_cons_of_mem _ hp))
    | true =>
      have none : as.filter busy=[] := by simpa [mark] using one
      have vacant := quietKids (i+1) as (fun g hg => by
        have := List.filter_eq_nil_iff.mp none g hg
        cases eq : busy g <;> simp_all)
      simp only [List.map_cons,forest,vacant,List.append_nil]
      intro p hp q hq
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp; obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
      exact wrap (all a List.mem_cons_self _ hx _ hy)

theorem linear (p : Pick) (h : Linear p) : Aligned (occupied p) := by
  cases p with
  | node k l e r a b ks =>
    rw [Linear] at h
    obtain ⟨rfl,rfl,num,rest⟩ := h
    have al := siblings 0 ks num (fun u hu => linear u (rest _ hu))
    cases r with
    | none => simpa [occupied,here] using al
    | some j =>
      simp only [occupied,here,Option.toList_some,Option.toList_none,List.map_nil,List.map_cons,
        List.append_nil,List.cons_append,List.nil_append]
      intro s hs t ht
      rcases List.mem_cons.mp hs with rfl|m <;> rcases List.mem_cons.mp ht with rfl|n
      · exact ⟨rfl,rfl,Or.inl (List.prefix_refl _)⟩
      · exact ⟨rfl,(al t n t n).1,Or.inl List.nil_prefix⟩
      · exact ⟨(al s m s m).1,rfl,Or.inr List.nil_prefix⟩
      · exact al _ m _ n
termination_by sizeOf p
decreasing_by decreasing_tactic

def three (p q z x : Site) : Option (Fin 3) :=
  if x=p then some 0 else if x=q then some 1 else if x=z then some 2 else none
theorem threeTags {p q z : Site} (pq : p≠q) (pz : p≠z) (qz : q≠z) :
    three p q z p=some 0 ∧ three p q z q=some 1 ∧ three p q z z=some 2 := by
  simp [three,Ne.symm pq,Ne.symm pz,Ne.symm qz]

theorem threeInj {p q z x y : Site} {i : Fin 3} (a : three p q z x=some i) (b : three p q z y=some i) :
    x=y := by
  unfold three at a b
  repeat' split at a
  all_goals repeat' split at b
  all_goals simp_all <;> subst i <;> contradiction

theorem occursOnce {α : Type} [DecidableEq α] (xs : List α) (nd : xs.Nodup) (v : α) (h : v∈xs) :
    xs.count v=1 := by
  induction xs with
  | nil => contradiction
  | cons a as ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    by_cases eq : a=v
    · subst a; simp [List.count_eq_zero_of_not_mem absent]
    · exact (List.count_cons_of_ne eq).trans (ih tail ((List.mem_cons.mp h).resolve_left (Ne.symm eq)))

theorem permThree {p q z : Site} (xs : List Site) (nd : xs.Nodup) (hp : p∈xs) (hq : q∈xs) (hz : z∈xs)
    (pq : p≠q) (pz : p≠z) (qz : q≠z) : (xs.filterMap (three p q z)).Perm [0,1,2] := by
  have tags := threeTags pq pz qz
  have nodup : (xs.filterMap (three p q z)).Nodup := by
    apply List.pairwise_filterMap.mpr (nd.imp ?_)
    intro a b ne i hi j hj eq
    subst j; exact ne (threeInj hi hj)
  apply List.perm_iff_count.mpr
  intro i
  have each : i=0 ∨ i=1 ∨ i=2 := by
    have bound := i.isLt
    rcases (show i.val=0 ∨ i.val=1 ∨ i.val=2 by omega) with a|b|c
    · exact Or.inl (Fin.ext a)
    · exact Or.inr (Or.inl (Fin.ext b))
    · exact Or.inr (Or.inr (Fin.ext c))
  have in_ : i∈xs.filterMap (three p q z) := by
    apply List.mem_filterMap.mpr
    rcases each with rfl|rfl|rfl
    · exact ⟨p,hp,tags.1⟩
    · exact ⟨q,hq,tags.2.1⟩
    · exact ⟨z,hz,tags.2.2⟩
  rw [occursOnce _ nodup _ in_]
  rcases each with rfl|rfl|rfl <;> decide

theorem selectThree {L : Nat} {t : Form} {p q z : Site} (hp : p∈hot L t) (hq : q∈hot L t) (hz : z∈hot L t)
    (pq : p≠q) (pz : p≠z) (qz : q≠z) (bad : Conflict p q) :
    ∃ X : Pick, erase X=t ∧ Valid L X ∧ (labels X).Perm [0,1,2] ∧ ¬Linear X := by
  let f := three p q z
  obtain ⟨base,valid,lab,loc⟩ := correct t L f
  have tags := threeTags pq pz qz
  refine ⟨select L f t,base,valid,lab ▸ permThree _ (nodup L t) hp hq hz pq pz qz,?_⟩
  intro h
  apply bad
  have al := linear _ h
  rw [loc] at al
  exact al p (List.mem_filter.mpr ⟨hp,by simp [active,f,tags.1]⟩)
    q (List.mem_filter.mpr ⟨hq,by simp [active,f,tags.2.1]⟩)
#print axioms selectThree
end MarkedPicking
