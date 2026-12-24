import TreeThree.TrioCut

/-! Both remaining maxima concern ordinary unordered triples of
one-colour trees. The budget counts the sum of their vertex counts.
In the middle game the unique singleton still costs one vertex. -/
namespace TreeThree.Trio
open TreeResearch GlobalExchange NativeBranches FundingShapes
open Eleven (Triple)
open TrioPrune (full half)
open Shift (Payload)
open Small (E)
open MarkedNext (SameTree)
open QuadPhase (Plain root Play)

variable {w : Bi} {a : Fin 3 → Bi} {T : Small.Bi} {t n m : Nat}

/-- Every component has at least two vertices. -/
def Thick (x : QuadPhase.Trio) := ∀ i, 2 ≤ (x i).n

/-- Exactly one singleton component. The other two have at least two vertices each. -/
def Middle (x : QuadPhase.Trio) := ∃ i, (x i).n = 1 ∧ ∀ j, j ≠ i → 2 ≤ (x j).n

/-- Longest legal play of unordered triples satisfying the given restriction. -/
def Maximum (P : QuadPhase.Trio → Prop) (t n : Nat) :=
  (∃ ys, Play t ys ∧ (∀ x ∈ ys, P x) ∧ ys.length = n) ∧
    ∀ ys, Play t ys → (∀ x ∈ ys, P x) → ys.length ≤ n

theorem Maximum.unique {P : QuadPhase.Trio → Prop} (a : Maximum P t n)
    (b : Maximum P t m) : n = m := by
  obtain ⟨xs,ok,p,l⟩ := a.1
  obtain ⟨ys,leg,q,k⟩ := b.1
  exact Nat.le_antisymm (l ▸ b.2 xs ok p) (k ▸ a.2 ys leg q)

theorem halfCriterion (s : Payload w) (p : Plain a) (e : SameTree (root w a) T) :
    E (real (half w)) T ↔ ∃ i, ∀ j, j ≠ i → 2 ≤ (a j).nodes.length := by
  constructor
  · intro h
    obtain ⟨f,inj,sub⟩ := QuadPhase.matchRoot s p (ProfileTrees.law.trans h e.2)
    refine ⟨f 0,?_⟩
    intro j ne
    obtain ⟨k,rfl⟩ := Finite.surjective_of_injective inj j
    cases k using Fin.cases with
    | zero => exact (ne rfl).elim
    | succ k => exact EChain.mono (sub k.succ)
  rintro ⟨i,h⟩
  let f := Equiv.swap (0 : Fin 3) i
  have z : f 0 = i := Equiv.swap_apply_left _ _
  refine ProfileTrees.law.trans ((NativeBranches.exact ..).mp
    (MixedOrder.frameEnter ⟨f,f.injective,?_⟩ _)) e.1
  intro j
  cases j using Fin.cases with
  | zero => exact DModel.green (p _)
  | succ k =>
    exact NineCover.greenEdge (p _) (h _ (fun eq =>
      k.succ_ne_zero (f.injective (eq.trans z.symm))))

theorem thickCriterion (s : Payload w) (p : Plain a) (e : SameTree (root w a) T) :
    AllThree w T ↔ ∀ i, 2 ≤ (a i).nodes.length := by
  constructor
  · exact fun h => (TrioPrune.heavy s p).mp (ProfileTrees.law.trans h.2 e.2)
  exact fun h => ⟨⟨a,p,e⟩,ProfileTrees.law.trans ((TrioPrune.heavy s p).mpr h) e.1⟩

theorem middleCriterion (s : Payload w) (p : Plain a) (e : SameTree (root w a) T) :
    Both w T ↔ ∃ i, (a i).nodes.length = 1 ∧ ∀ j, j ≠ i → 2 ≤ (a j).nodes.length := by
  rw [Both,←pairIff s,halfCriterion s p e]
  constructor
  · rintro ⟨⟨g,no⟩,i,h⟩
    refine ⟨i,?_,h⟩
    have pos := NineCover.pos (a i)
    by_contra bad
    apply no
    refine ((thickCriterion s p e).mpr ?_).2
    intro j
    by_cases he : j = i
    · rw [he]; omega
    exact h j he
  rintro ⟨i,one,h⟩
  refine ⟨⟨⟨a,p,e⟩,?_⟩,i,h⟩
  intro g
  have := (thickCriterion s p e).mp ⟨⟨a,p,e⟩,g⟩ i
  omega

private theorem transport (s : Payload w) (t : Nat) {A : Small.Bi → Prop}
    (H : (Fin 3 → Nat) → Prop)
    (all : ∀ T, A T → Triple w T)
    (rule : ∀ {a T}, Plain a → SameTree (root w a) T → (A T ↔ H (fun i => (a i).nodes.length))) :
    Maximum (fun x => H (fun i => (x i).n)) t (peak (t+5) A) := by
  constructor
  · obtain ⟨xs,ok,permit,len⟩ := (peakSpec (t+5) A).1
    obtain ⟨ys,leg,k,each⟩ := QuadPhase.unpackTriple s ok (fun U m => all U (permit U m))
    refine ⟨ys,leg,?_,k.trans len⟩
    intro x m
    obtain ⟨U,b,a,rfl,p,e⟩ := each x m
    exact (rule p e).mp (permit U b)
  intro ys ok permit
  obtain ⟨leg,_⟩ := QuadPhase.packTriple s ok
  have cap := (peakSpec (t+5) A).2 _ leg (by
    intro T m
    obtain ⟨x,b,rfl⟩ := List.mem_map.mp m
    have id := (NativeBranches.exact ..).mp (EChain.self (root w (QuadPhase.place x)))
    apply (rule (QuadPhase.placePlain x) ⟨id,id⟩).mpr
    simp only [QuadPhase.place,NativeAddresses.size]
    exact permit x b)
  rwa [List.length_map] at cap

theorem thickMaximum (s : Payload w) (t : Nat) :
    Maximum Thick t (peak (t+5) (AllThree w)) :=
  transport s t (fun r => ∀ i, 2 ≤ r i) (fun _ h => h.1) (thickCriterion s)

theorem middleMaximum (s : Payload w) (t : Nat) :
    Maximum Middle t (peak (t+5) (Both w)) :=
  transport s t (fun r => ∃ i, r i = 1 ∧ ∀ j, j ≠ i → 2 ≤ r j)
    (fun _ h => by rw [Both,←pairIff s] at h; exact h.1.1) (middleCriterion s)

theorem thickExists (t : Nat) : ∃ n, Maximum Thick t n :=
  ⟨_,thickMaximum (w:=DPrelude.green 2) (.inl rfl) t⟩

theorem middleExists (t : Nat) : ∃ n, Maximum Middle t n :=
  ⟨_,middleMaximum (w:=DPrelude.green 2) (.inl rfl) t⟩

noncomputable def thick (t : Nat) := (thickExists t).choose
noncomputable def middle (t : Nat) := (middleExists t).choose

theorem thickSpec (t : Nat) : Maximum Thick t (thick t) := (thickExists t).choose_spec
theorem middleSpec (t : Nat) : Maximum Middle t (middle t) := (middleExists t).choose_spec

theorem thickEq (s : Payload w) (t : Nat) : peak (t+5) (AllThree w) = thick t :=
  (thickMaximum s t).unique (thickSpec t)

theorem middleEq (s : Payload w) (t : Nat) : peak (t+5) (Both w) = middle t :=
  (middleMaximum s t).unique (middleSpec t)

#print axioms thickSpec
#print axioms middleSpec
#print axioms thickEq
#print axioms middleEq
end TreeThree.Trio
