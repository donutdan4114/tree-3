import TreeThree.ProfileTrees

/-! Rigidity at a missing extension. In a convex game, test only the
immediate predecessors of the candidate. If one candidate is absent,
the previous scheduling inequality is tight. Each newly released tree
rules out exactly the same candidates. -/
namespace TreeThree.ProfileTrees
open TreeResearch Profile
open scoped Classical
variable {q t j : Nat} {A : Tree q → Prop} {xs : List (Tree q)} {x y : Tree q}

def Next (A : Tree q → Prop) (xs : List (Tree q)) (k : Nat) (x : Tree q) :=
  A x ∧ x.n = k+1 ∧ ∀ z : Tree q, A z → z.n=k → E z x → Present E xs z

def Prior (xs : List (Tree q)) (t j : Nat) (y : Tree q) :=
  0 < j ∧ Ready E Tree.n xs (t+j-1) y

def New (xs : List (Tree q)) (t j : Nat) (y : Tree q) :=
  Ready E Tree.n xs (t+j) y ∧ ¬Prior xs t j y

noncomputable def priorCount (xs : List (Tree q)) (t j : Nat) :=
  xs.countP (fun y => decide (Prior xs t j y))

theorem before (m : Maxed E Tree.n A t xs) (valid : j < xs.length) :
    j ≤ priorCount xs t j := by
  cases j with
  | zero => exact Nat.zero_le _
  | succ i =>
    have eq : priorCount xs t (i+1) = number E Tree.n xs (t+i) := by
      apply List.countP_congr
      intro y _
      simp [Prior, show t + (i+1) - 1 = t+i by omega]
    rw [eq]
    exact m.1.2 i (by omega)

theorem oldFree (c : Convex A) (m : Maxed E Tree.n A t xs)
    (nx : Next A xs (t+j) x) (hy : y ∈ xs) (r : Prior xs t j y) :
    Ready E Tree.n xs (t+j) y ∧ ¬E y x := by
  have r' := r.2
  refine ⟨fun z hz e => Nat.le_trans (r' z hz e) (by omega),?_⟩
  rintro ⟨f⟩
  have small := r' y hy (law.refl y)
  have sz := nx.2.1
  obtain ⟨z,n,g,h,_⟩ := MarkedPruning.interpolate f (show y.n ≤ t+j by omega) (by omega)
  obtain ⟨w,hw,e,_⟩ := nx.2.2 z (c (m.2.1 y hy) ⟨g⟩ ⟨h⟩ nx.1) n ⟨h⟩
  have := mono e
  have := r' w hw (law.trans ⟨g⟩ e)
  have := r.1
  omega

/-- The only threshold capable of blocking this candidate is its
immediately preceding rank. -/
theorem lastOnly (c : Convex A) (m : Maxed E Tree.n A t xs)
    (nx : Next A xs (t+j) x) (valid : j < xs.length) (miss : ¬Present E xs x) :
    free E Tree.n xs (t+j) x ≤ j := by
  have blocked : Blocked E Tree.n xs t x := Classical.byContradiction
    (fun h => m.2.2 x nx.1 ((insert law m.1).mpr ⟨miss,h⟩))
  obtain ⟨i,_,lo,upper⟩ := blocked
  have sz := nx.2.1
  by_cases eq : i=j
  · exact eq ▸ upper
  have lt : i<j := by omega
  have more := m.1.2 i (by omega)
  have keep : number E Tree.n xs (t+i) ≤ free E Tree.n xs (t+i) x := by
    apply List.countP_mono_left
    intro y hy h
    have r : Ready E Tree.n xs (t+i) y := of_decide_eq_true h
    exact decide_eq_true ⟨r,(oldFree c m nx hy
      ⟨by omega,fun z hz e => Nat.le_trans (r z hz e) (by omega)⟩).2⟩
  omega

private theorem strictCount {α : Type} {p r : α → Bool} {l : List α} {z : α}
    (sub : ∀ y∈l, p y → r y) (hz : z∈l) (h : ¬p z) (g : r z) :
    l.countP p < l.countP r := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hz
  have perm : (a++z::b).Perm (z::(a++b)) := List.perm_middle
  have le : (a++b).countP p ≤ (a++b).countP r :=
    List.countP_mono_left (fun y hy => sub y (perm.mem_iff.mpr (.tail _ hy)))
  rw [perm.countP_eq,perm.countP_eq,List.countP_cons,List.countP_cons,if_neg h,if_pos g]
  omega

theorem rigid (c : Convex A) (m : Maxed E Tree.n A t xs)
    (nx : Next A xs (t+j) x) (valid : j < xs.length) (miss : ¬Present E xs x) :
    priorCount xs t j = j ∧ (∀ y∈xs, New xs t j y → E y x) ∧
    ∃ y∈xs, New xs t j y := by
  have hi := lastOnly c m nx valid miss
  have lo := before m valid
  have sub : ∀ y∈xs, decide (Prior xs t j y) →
      decide (Ready E Tree.n xs (t+j) y ∧ ¬ E y x) :=
    fun _ hy h => decide_eq_true (oldFree c m nx hy (of_decide_eq_true h))
  have le : priorCount xs t j ≤ free E Tree.n xs (t+j) x :=
    List.countP_mono_left sub
  refine ⟨by omega,?_,?_⟩
  · intro y hy fresh
    apply Classical.byContradiction
    intro no
    have lt : priorCount xs t j < free E Tree.n xs (t+j) x :=
      strictCount sub hy (fun h => fresh.2 (of_decide_eq_true h))
        (decide_eq_true ⟨fresh.1,no⟩)
    omega
  · apply Classical.byContradiction
    intro no
    have lim := m.1.2 j valid
    have cmp : number E Tree.n xs (t+j) ≤ priorCount xs t j := by
      apply List.countP_mono_left
      intro y hy h
      exact decide_eq_true (Classical.byContradiction fun notOld =>
        no ⟨y,hy,of_decide_eq_true h,notOld⟩)
    omega

/-- Either every eligible successor whose immediate predecessors have
been selected is taken, or a single witness determines every omission.
In the latter case all newly released witnesses give identical tests. -/
theorem transition (c : Convex A) (m : Maxed E Tree.n A t xs) (valid : j < xs.length) :
    (∀ x, Next A xs (t+j) x → Present E xs x) ∨
    (priorCount xs t j = j ∧ (∃ y∈xs, New xs t j y) ∧
      ∀ y∈xs, New xs t j y → ∀ x, Next A xs (t+j) x → (Present E xs x ↔ ¬ E y x)) := by
  by_cases all : ∀ x, Next A xs (t+j) x → Present E xs x
  · exact .inl all
  obtain ⟨x,hx⟩ := Classical.not_forall.mp all
  have nx := Classical.byContradiction (fun h => hx (fun g => (h g).elim))
  have miss := fun e => hx (fun _ => e)
  have r := rigid c m nx valid miss
  refine .inr ⟨r.1,r.2.2,?_⟩
  intro y hy fresh z nz
  constructor
  · intro sel
    exact (m.layer law mono nz.1 nz.2.1 (by omega)).mp sel y hy fresh.1
  · intro no
    exact Classical.byContradiction (fun absent => no ((rigid c m nz valid absent).2.1 y hy fresh))

#print axioms rigid
#print axioms transition
end TreeThree.ProfileTrees
