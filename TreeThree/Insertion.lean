import TreeThree.Profile

/-! Characterize when one new object can be inserted, allowing the
entire old schedule to be rearranged. A failed insertion always has a
particular threshold witnessing the obstruction. -/
namespace TreeThree.Profile
open scoped Classical

variable {α : Type} {R : α → α → Prop} {w : α → Nat} {xs : List α} {t k : Nat} {x : α}

def Present (R : α → α → Prop) (xs : List α) (x : α) :=
  ∃ y ∈ xs, R x y ∧ R y x

noncomputable def free (R : α → α → Prop) (w : α → Nat) (xs : List α) (k : Nat) (x : α) :=
  xs.countP (fun y => decide (Ready R w xs k y ∧ ¬R y x))

def Blocked (R : α → α → Prop) (w : α → Nat) (xs : List α) (t : Nat) (x : α) :=
  ∃ j ≤ xs.length, t+j < w x ∧ free R w xs (t+j) x ≤ j

theorem affordable_all (law : Law R) (h : Fits R w t xs) :
    ∀ y∈xs, w y ≤ t+xs.length := by
  intro y hy
  have pos := List.length_pos_of_mem hy
  have a := h.2 (xs.length-1) (by omega)
  have eq : number R w xs (t+(xs.length-1)) = xs.length :=
    Nat.le_antisymm List.countP_le_length (by omega)
  have ready : Ready R w xs (t+(xs.length-1)) y := of_decide_eq_true
    (List.countP_eq_length.mp eq y hy)
  have := ready y hy (law.refl y)
  omega

theorem unpaid (law : Law R) (gt : k < w x) :
    number R w (x::xs) k = free R w xs k x := by
  have no : ¬Ready R w (x::xs) k x :=
    fun h => Nat.not_le_of_lt gt (h x (.head _) (law.refl x))
  unfold number free
  rw [List.countP_cons,if_neg (fun h => no (of_decide_eq_true h)),Nat.add_zero]
  apply List.countP_congr
  intro y _
  simp only [decide_eq_true_eq,Ready,List.forall_mem_cons]
  exact ⟨fun h => ⟨h.2,fun e => Nat.not_le_of_lt gt (h.1 e)⟩,
    fun h => ⟨fun e => (h.2 e).elim,h.1⟩⟩

private theorem paid (ok : w x ≤ k) :
    number R w xs k ≤ number R w (x::xs) k := by
  unfold number
  rw [List.countP_cons]
  apply Nat.le_trans _ (Nat.le_add_right ..)
  apply List.countP_mono_left
  intro y hy
  simp only [decide_eq_true_eq,Ready,List.forall_mem_cons,ok,implies_true,true_and]
  exact id

theorem insert (law : Law R) (h : Fits R w t xs) :
    Fits R w t (x::xs) ↔ ¬Present R xs x ∧ ¬Blocked R w xs t x := by
  constructor
  · intro fit
    constructor
    · rintro ⟨y,hy,e⟩
      exact (List.pairwise_cons.mp fit.1).1 y hy e
    · rintro ⟨j,hj,gt,bound⟩
      have cap := fit.2 j (Nat.lt_succ_of_le hj)
      rw [unpaid law gt] at cap
      exact Nat.not_le_of_lt cap bound
  · rintro ⟨fresh,ok⟩
    refine ⟨List.pairwise_cons.mpr ⟨fun y hy e => fresh ⟨y,hy,e⟩,h.1⟩,?_⟩
    intro j hj
    have le := Nat.le_of_lt_succ hj
    by_cases lt : t+j < w x
    · rw [unpaid law lt]
      exact Nat.lt_of_not_ge (fun b => ok ⟨j,le,lt,b⟩)
    have can := Nat.le_of_not_gt lt
    rcases Nat.eq_or_lt_of_le le with rfl|less
    · have e : number R w (x::xs) (t+xs.length) = (x::xs).length := by
        apply List.countP_eq_length.mpr
        intro y _
        apply decide_eq_true
        intro z hz _
        rcases List.mem_cons.mp hz with rfl|mem
        · exact can
        · exact affordable_all law h z mem
      rw [e,List.length_cons]
      omega
    · exact Nat.lt_of_lt_of_le (h.2 _ less) (paid can)

theorem blocked_hits (h : Fits R w t xs) (fit : w x ≤ t+xs.length)
    (bad : Blocked R w xs t x) :
    ∃ k, t ≤ k ∧ k < w x ∧ ∃ y ∈ xs, Ready R w xs k y ∧ R y x := by
  obtain ⟨j,le,gt,cap⟩ := bad
  refine ⟨t+j,Nat.le_add_right _ _,gt,?_⟩
  apply Classical.byContradiction
  intro none
  have lim := h.2 j (by omega)
  have sub : number R w xs (t+j) ≤ free R w xs (t+j) x := by
    apply List.countP_mono_left
    intro y hy ok
    have r : Ready R w xs (t+j) y := of_decide_eq_true ok
    exact decide_eq_true ⟨r,fun e => none ⟨y,hy,r,e⟩⟩
  omega

/-- In an insertion-maximal collection, any missing affordable x has
a smaller selected object all of whose selected superobjects have
weight strictly below that of x. Equivalently the down-sets of all
larger selections plus this test determine the next layer. -/
def Maxed (R : α → α → Prop) (w : α → Nat) (A : α → Prop) (t : Nat) (xs : List α) :=
  Fits R w t xs ∧ (∀ z∈xs, A z) ∧ ∀ z, A z → ¬Fits R w t (z::xs)

variable {A : α → Prop}

theorem Maxed.missing (m : Maxed R w A t xs) (law : Law R) (a : A x)
    (fit : w x ≤ t+xs.length) (miss : ¬Present R xs x) :
    ∃ k, t ≤ k ∧ k < w x ∧ ∃ y∈xs, Ready R w xs k y ∧ R y x :=
  blocked_hits m.1 fit (Classical.byContradiction fun h =>
    m.2.2 x a ((insert law m.1).mpr ⟨miss,h⟩))

theorem Maxed.downward (m : Maxed R w A t xs) (law : Law R)
    (mono : ∀ {u v}, R u v → w u ≤ w v)
    (a : A x) {z : α} (hz : z∈xs) (e : R x z) : Present R xs x := by
  apply Classical.byContradiction
  intro miss
  have sz := mono e
  obtain ⟨k,_,lt,y,hy,r,f⟩ := m.missing law a
    (Nat.le_trans sz (affordable_all law m.1 z hz)) miss
  have := r z hz (law.trans f e)
  omega

theorem Maxed.initial (m : Maxed R w A t xs) (law : Law R)
    (a : A x) (fit : w x ≤ t) : Present R xs x := by
  apply Classical.byContradiction
  intro miss
  obtain ⟨k,lo,lt,_⟩ := m.missing law a (by omega) miss
  omega

theorem Maxed.layer (m : Maxed R w A t xs) (law : Law R)
    (mono : ∀ {u v}, R u v → w u ≤ w v)
    (a : A x) (size : w x = k+1) (range : k < t+xs.length) :
    Present R xs x ↔ ∀ y ∈ xs, Ready R w xs k y → ¬R y x := by
  constructor
  · rintro ⟨z,hz,f,_⟩ y hy r e
    have := r z hz (law.trans e f)
    have := mono f
    omega
  · intro none
    apply Classical.byContradiction
    intro miss
    obtain ⟨i,_,lt,y,hy,r,e⟩ := m.missing law a (by omega) miss
    exact none y hy (fun u hu h => Nat.le_trans (r u hu h) (by omega)) e

#print axioms insert
#print axioms Maxed.layer
end TreeThree.Profile
