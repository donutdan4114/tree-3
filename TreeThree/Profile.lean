import GlobalExchange

/-! Scheduling a finite set of moves depends only on how many have
all their selected superobjects within each successive budget. The
criterion uses a preorder and tolerates different presentations of
the same object, provided no pair of equivalent copies is selected. -/
namespace TreeThree.Profile
open TreeResearch
open scoped Classical

variable {α : Type}

structure Law (R : α → α → Prop) : Prop where
  refl : ∀ a, R a a
  trans : ∀ {x y z}, R x y → R y z → R x z

def Different (R : α → α → Prop) (x y : α) := ¬(R x y ∧ R y x)
def Unique (R : α → α → Prop) (xs : List α) := xs.Pairwise (Different R)

def Ready (R : α → α → Prop) (w : α → Nat) (xs : List α) (k : Nat) (x : α) :=
  ∀ y∈xs, R x y → w y ≤ k

noncomputable def number (R : α → α → Prop) (w : α → Nat) (xs : List α) (k : Nat) :=
  xs.countP (fun x => decide (Ready R w xs k x))

def Fits (R : α → α → Prop) (w : α → Nat) (t : Nat) (xs : List α) :=
  Unique R xs ∧ ∀ j < xs.length, j < number R w xs (t+j)

variable {R : α → α → Prop} {w : α → Nat} {xs ys : List α} {t k : Nat} {x : α}

theorem number_perm (p : xs.Perm ys) : number R w xs k = number R w ys k := by
  unfold number
  rw [p.countP_eq]
  apply List.countP_congr
  intro a _
  simp only [decide_eq_true_eq,Ready,p.mem_iff]

theorem fits_perm (p : xs.Perm ys) (h : Fits R w t xs) : Fits R w t ys := by
  refine ⟨p.pairwise h.1 (fun h g => h ⟨g.2,g.1⟩),?_⟩
  intro j hj
  rw [←number_perm p]
  exact h.2 j (by rwa [p.length_eq])

theorem step (ok : w x ≤ k) (avoid : ∀ y∈xs, ¬R x y) :
    number R w (x::xs) k = number R w xs k + 1 := by
  have first : Ready R w (x::xs) k x := by
    intro z hz e
    rcases List.mem_cons.mp hz with rfl|h
    · exact ok
    · exact (avoid z h e).elim
  unfold number
  rw [List.countP_cons,if_pos (decide_eq_true first)]
  congr 1
  apply List.countP_congr
  intro z _
  simp only [decide_eq_true_eq,Ready,List.forall_mem_cons,ok,implies_true,true_and]

theorem necessary (h : Legal R w t xs) : Fits R w t xs := by
  induction xs generalizing t with
  | nil => exact ⟨.nil,by simp⟩
  | cons x xs ih =>
    have tl := ih h.2.2
    refine ⟨List.pairwise_cons.mpr ⟨fun y hy e => h.2.1 _ hy e.1,tl.1⟩,?_⟩
    intro j hj
    rw [step (Nat.le_trans h.1 (Nat.le_add_right ..)) h.2.1]
    cases j with
    | zero => omega
    | succ i =>
      rw [show t+(i+1)=t+1+i by omega]
      exact Nat.succ_lt_succ (tl.2 i (Nat.lt_of_succ_lt_succ hj))

private theorem climb (law : Law R) (xs : List α) (x : α) :
    ∃ z, (z=x ∨ z∈xs) ∧ R x z ∧ ∀ y∈xs, R z y → R y z := by
  induction xs generalizing x with
  | nil => exact ⟨x,.inl rfl,law.refl _,by simp⟩
  | cons a xs ih =>
    obtain ⟨z,hz,rel,top⟩ := ih x
    by_cases up : R z a
    · obtain ⟨u,hu,au,high⟩ := ih a
      refine ⟨u,.inr (List.mem_cons.mpr hu),law.trans rel (law.trans up au),?_⟩
      intro y hy e
      rcases List.mem_cons.mp hy with rfl|h
      · exact au
      · exact high y h e
    · refine ⟨z,hz.imp_right (List.mem_cons_of_mem _),rel,?_⟩
      intro y hy e
      rcases List.mem_cons.mp hy with rfl|h
      · exact (up e).elim
      · exact top y h e

theorem candidate (law : Law R) (h : Fits R w t xs) (ne : 0 < xs.length) :
    ∃ x∈xs, w x ≤ t ∧ ∀ y∈xs, R x y → R y x := by
  obtain ⟨a,ha,d⟩ := List.countP_pos_iff.mp (h.2 0 ne)
  obtain ⟨z,hz,rel,top⟩ := climb law xs a
  have mem : z ∈ xs := hz.elim (fun e => e.symm ▸ ha) id
  exact ⟨z,mem,of_decide_eq_true d z mem rel,top⟩

/-- Every currently affordable maximal element of this collection
may be removed first. All later count requirements remain satisfied. -/
theorem drop (h : Fits R w t (x::xs)) (fit : w x ≤ t)
    (top : ∀ y∈xs, R x y → R y x) :
    (∀ y∈xs, ¬R x y) ∧ Fits R w (t+1) xs := by
  obtain ⟨sep,tail⟩ := List.pairwise_cons.mp h.1
  have no : ∀ y∈xs, ¬R x y := fun y hy e => sep _ hy ⟨e,top _ hy e⟩
  refine ⟨no,tail,?_⟩
  intro j hj
  have lim := h.2 (j+1) (Nat.succ_lt_succ hj)
  rw [step (Nat.le_trans fit (Nat.le_add_right ..)) no,
    show t+(j+1)=t+1+j by omega] at lim
  exact Nat.lt_of_succ_lt_succ lim

theorem sufficient {xs : List α} {t : Nat} (law : Law R) (h : Fits R w t xs) :
    ∃ ys, xs.Perm ys ∧ Legal R w t ys := by
  by_cases ne : 0 < xs.length
  · obtain ⟨x,hx,fit,top⟩ := candidate law h ne
    obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hx
    have p : (a++x::b).Perm (x::(a++b)) := List.perm_middle
    have rest := drop (fits_perm p h) fit (fun y hy => top y (p.mem_iff.mpr (.tail _ hy)))
    obtain ⟨zs,q,good⟩ := sufficient law rest.2
    exact ⟨x::zs,p.trans (q.cons _),fit,fun y hy => rest.1 y (q.mem_iff.mpr hy),good⟩
  · have emp := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos ne)
    subst xs
    exact ⟨[],List.Perm.refl _,trivial⟩
termination_by xs.length
decreasing_by simp_wf; subst xs; simp

theorem schedule (law : Law R) :
    Fits R w t xs ↔ ∃ ys, xs.Perm ys ∧ Legal R w t ys :=
  ⟨sufficient law,by rintro ⟨ys,p,h⟩; exact fits_perm p.symm (necessary h)⟩

#print axioms schedule
end TreeThree.Profile
