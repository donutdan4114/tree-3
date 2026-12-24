import TreeThree.TrioNextAdaptive

/-! Once the high ranks have a single nested family of lower sets,
an optimal continuation is specified by two finite counts. -/
namespace TreeThree.TagTail
open TreeResearch TrioNext
open QuadPhase (Trio Match cost Play)
open Profile (Present)
open scoped Classical
variable {x y z : Trio} {xs pre tail : List Trio} {t s b : Nat} {P : Trio → Prop}

/-- For any two surviving shapes at or above the allowance, every
pruning of the first that fits in the size of the second embeds there. -/
def Locked (s : Nat) (P : Trio → Prop) :=
  ∀ ⦃x y z⦄, P x → P y → P z → s ≤ cost x → s ≤ cost y →
    Match z x → cost z ≤ cost y → Match z y

def Hits (s : Nat) (P : Trio → Prop) :=
  ∀ ⦃x⦄, P x → s ≤ cost x → ∃ y, P y ∧ cost y = s ∧ Match y x

/-- Check only the affordable ranks. A move strictly below the allowance
contributes one unit of delay if it embeds in no survivor of cost exactly s. -/
def Spare (s : Nat) (P : Trio → Prop) (x : Trio) :=
  cost x < s ∧ ∀ y, P y → cost y = s → ¬ Match x y

noncomputable def delay (s : Nat) (P : Trio → Prop) (xs : List Trio) :=
  xs.countP fun x => decide (Spare s P x)

def Catalog (P : Trio → Prop) (S : Finset (Set Trio)) :=
  ∀ r, r ∈ S ↔ ∃ x, P x ∧ shape x = r

/-- The two sets are determined entirely by P and s. -/
def Formula (s : Nat) (P : Trio → Prop) (n : Nat) :=
  ∃ D F : Finset (Set Trio), Catalog (fun x => P x ∧ Spare s P x) D ∧
    Catalog (fun x => P x ∧ cost x ≤ s + D.card) F ∧ F.card = n

theorem Formula.unique {m n} (a : Formula s P m) (d : Formula s P n) : m = n := by
  obtain ⟨D,F,c,e,rfl⟩ := a
  obtain ⟨U,G,u,g,rfl⟩ := d
  have h : D = U := Finset.ext fun r => (c r).trans (u r).symm
  subst U
  exact congrArg Finset.card (Finset.ext fun r => (e r).trans (g r).symm)

theorem hits (pr : Prunable P b) (lo : b ≤ s) : Hits s (Live P pre) := by
  intro x p l
  obtain ⟨y,a,m,e⟩ := pr.between p.1 lo l
  exact ⟨y,⟨a,fun z mem f => p.2 _ mem (law.trans f e)⟩,m,e⟩

theorem avoid (lock : Locked s P) (hit : Hits s P) (a : P x) (d : Spare s P x)
    (c : P y) (high : s ≤ cost y) : ¬ Match x y := by
  intro e
  obtain ⟨z,g,m,_⟩ := hit c high
  exact d.2 z g m (lock c g a high m.ge e (d.1.le.trans m.ge))

/-- D outsiders suffice to play through the entire rank s + D.
The insertion obstruction would require strictly fewer ready outsiders. -/
theorem complete (lock : Locked s P) (hit : Hits s P) (opt : Opt s P xs) (a : P x)
    (fit : cost x ≤ s + delay s P xs) : Present Match xs x := by
  by_contra miss
  apply opt.maxed.2.2 x a
  refine (Profile.insert law opt.maxed.1).mpr ⟨miss,?_⟩
  rintro ⟨j,_,gt,cap⟩
  have le : delay s P xs ≤ Profile.free Match cost xs (s+j) x := by
    apply List.countP_mono_left
    intro y m ok
    have d : Spare s P y := of_decide_eq_true ok
    refine decide_eq_true ⟨?_,avoid lock hit (opt.2.1 y m) d a (by omega)⟩
    intro z n e
    by_contra! bad
    exact avoid lock hit (opt.2.1 y m) d (opt.2.1 z n) (by omega) e
  omega

/-- Anything above rank s + D has too few unrelated moves to pay for it. -/
theorem bound (lock : Locked s P) (opt : Opt s P xs) (m : x ∈ xs) :
    cost x ≤ s + delay s P xs := by
  by_contra! high
  have d : delay s P xs < xs.length := by
    have le : delay s P xs ≤ xs.length := List.countP_le_length
    by_contra! ge
    have h : Spare s P x := of_decide_eq_true (List.countP_eq_length.mp (le.antisymm ge) x m)
    have := h.1
    omega
  have le : Profile.number Match cost xs (s + delay s P xs) ≤ delay s P xs := by
    apply List.countP_mono_left
    intro y n ok
    have h : Profile.Ready Match cost xs (s + delay s P xs) y := of_decide_eq_true ok
    have l := h y n (law.refl _)
    have ne : ¬ Match y x := fun e => Nat.not_lt_of_ge (h x m e) high
    apply decide_eq_true
    refine ⟨?_,fun z p q e => ne (lock p (opt.2.1 x m) (opt.2.1 y n) q.ge (by omega) e (by omega))⟩
    by_contra! big
    exact ne (lock (opt.2.1 y n) (opt.2.1 x m) (opt.2.1 y n) big (by omega) (law.refl _) (by omega))
  exact Nat.not_lt_of_ge le (opt.maxed.1.2 _ d)

theorem outsiders (opt : Opt s P xs) :
    ∃ D, Catalog (fun x => P x ∧ Spare s P x) D ∧ D.card = delay s P xs := by
  let ys := xs.filter fun x => decide (Spare s P x)
  have all : Lists (fun x => P x ∧ Spare s P x) [] ys := by
    refine ⟨?_,?_,?_⟩
    · intro x m
      obtain ⟨n,d⟩ := List.mem_filter.mp m
      exact ⟨⟨opt.2.1 x n,of_decide_eq_true d⟩,by simp⟩
    · rw [List.Nodup,List.pairwise_map]
      have uniq : Profile.Unique Match ys := opt.maxed.1.1.sublist (List.filter_sublist ..)
      exact uniq.imp (fun z e => z (shapeEq.mp e))
    rintro x ⟨⟨a,g⟩,_⟩
    obtain ⟨y,m,e,f⟩ := opt.maxed.initial law a g.1.le
    have v : Spare s P y :=
      ⟨(mono f).trans_lt g.1,fun z p q u => g.2 z p q (law.trans e u)⟩
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨m,decide_eq_true v⟩,shapeEq.mpr ⟨f,e⟩⟩
  obtain ⟨D,c,u⟩ := all.card
  refine ⟨D,?_,by simpa only [delay,List.countP_eq_length_filter,ys] using c⟩
  intro r
  simpa [Live] using u r

theorem counted (lock : Locked s P) (hit : Hits s P) (opt : Opt s P xs) :
    Formula s P xs.length := by
  obtain ⟨D,c,h⟩ := outsiders opt
  have all : Lists (fun x => P x ∧ cost x ≤ s+D.card) [] xs := by
    rw [h]
    refine ⟨fun x m => ⟨⟨opt.2.1 _ m,bound lock opt m⟩,by simp⟩,?_,?_⟩
    · rw [List.Nodup,List.pairwise_map]
      exact opt.maxed.1.1.imp (fun z e => z (shapeEq.mp e))
    rintro x ⟨⟨a,g⟩,_⟩
    obtain ⟨y,m,e,f⟩ := complete lock hit opt a g
    exact List.mem_map.mpr ⟨_,m,shapeEq.mpr ⟨f,e⟩⟩
  obtain ⟨F,n,l⟩ := all.card
  refine ⟨D,F,c,?_,n⟩
  intro r
  simpa [Live] using l r

#print axioms Formula.unique
#print axioms counted
end TreeThree.TagTail
