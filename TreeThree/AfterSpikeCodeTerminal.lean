import TreeThree.AfterSpikeCodeStem

/-! At the first maximum-degree vertex the spike obstruction allows
at most one nonleaf child. Its code is a comb and has no internal
vertex of high degree, even if the original child did. -/
noncomputable section
namespace TreeThree.AfterSpikeCode
open TreeResearch
open ProfileTrees (E)
open RayShape (align node up bush tip chain ray child tipIn project)
open GuardPair (fork)
open StarWarm (graft arms)
open CombLevels (Word tree)
open StrictSeeds (spike)
variable {n : Nat} {T U X Y C V : Tree 1}
  {f g : Fin (n+2) → Tree 1}

def Input (n : Nat) (C T : Tree 1) :=
  ¬ E (StarWarm.B (n+1)) T ∧ ¬ E (spike n) T ∧ ¬ E C T

structure Terminal (n : Nat) (C : Tree 1) where
  word : (Fin (n+2) → Tree 1) → Word
  good : ∀ f, Input n C (node f) →
    Inside.Safe n (graft (n+1) (tree (word f))) ∧
    PairStart.Big (n+1) (graft (n+1) (tree (word f))) ∧
    (graft (n+1) (tree (word f))).n ≤ 4*(node f).n
  back : ∀ f g, Input n C (node f) → Input n C (node g) →
    E (graft (n+1) (tree (word f))) (graft (n+1) (tree (word g))) →
    E (node f) (node g)

theorem noAbove (n : Nat) (w : Word) :
    ¬ E (up (bush 3)) (graft (n+1) (tree w)) := by
  have dive {i} (e : E (bush 3) (arms (n+1) (tree w) i)) : False := by
    cases i using Fin.cases with
    | zero => exact StarWarm.combLow w e
    | succ _ => exact StarWarm.combLow w (ProfileTrees.law.trans e (tipIn _))
  intro e
  rcases project e with ⟨_,_,s⟩|⟨_,a⟩
  · exact dive (s 0)
  exact dive (ProfileTrees.law.trans (RayShape.upIn _) a)

private theorem spikeAt (i j : Fin (n+2)) (ne : j ≠ i)
    (a : 2 ≤ (f i).n) (b : 2 ≤ (f j).n) : E (spike n) (node f) := by
  let e := Equiv.swap 0 i
  let u := Fin.succ (0 : Fin (n+1))
  have zero : e 0 = i := Equiv.swap_apply_left ..
  have nj : e.symm j ≠ 0 := by
    intro h
    exact ne ((e.apply_symm_apply j).symm.trans ((congrArg e h).trans zero))
  let p := (Equiv.swap u (e.symm j)).trans e
  have p0 : p 0 = i := by
    change e (Equiv.swap u (e.symm j) 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm nj.symm,zero]
  have pu : p u = j := by
    change e (Equiv.swap u (e.symm j) u) = j
    rw [Equiv.swap_apply_left,e.apply_symm_apply]
  apply align p p.injective
  intro k
  cases k using Fin.cases with
  | zero => rw [p0]; exact RayShape.edge a
  | succ k =>
    cases k using Fin.cases with
    | zero => rw [pu]; exact RayShape.edge b
    | succ _ => exact tipIn _

private theorem single (miss : ¬ E (spike n) (node f)) :
    ∃ i, ∀ j, j ≠ i → (f j).n = 1 := by
  by_cases h : ∃ i, 2 ≤ (f i).n
  · obtain ⟨i,a⟩ := h
    refine ⟨i,?_⟩
    intro j ne
    have pos := (f j).nonempty
    by_contra bad
    exact miss (spikeAt i j ne a (by omega))
  push_neg at h
  exact ⟨0,fun j _ => by have := h j; have := (f j).nonempty; omega⟩

theorem oneArm (miss : ¬ E (spike n) (node f)) :
    ∃ X, E (node f) (graft (n+1) X) ∧ E (graft (n+1) X) (node f) := by
  obtain ⟨i,h⟩ := single miss
  let e := Equiv.swap 0 i
  have zero : e 0 = i := Equiv.swap_apply_left ..
  refine ⟨f i,?_,?_⟩
  · apply align e.symm e.symm.injective
    intro j
    by_cases eq : j=i
    · subst j
      have l : e.symm i = 0 := e.symm_apply_eq.mpr zero.symm
      rw [l]
      exact ProfileTrees.law.refl _
    exact ProfileTrees.law.trans (RayShape.one (h j eq)) (tipIn _)
  · apply align e e.injective
    intro j
    cases j using Fin.cases with
    | zero => rw [zero]; exact ProfileTrees.law.refl _
    | succ _ => exact tipIn _

/-- Three possible forbidden active children. For the first two the
code has exactly d forks. For the last, only one is needed. -/
theorem payload (d : Nat) (hd : 1 ≤ d)
    (h : V = chain 3 ∨ V = up (bush 2) ∨ V = fork tip (chain 1)) :
    ∃ c : Tree 1 → Word,
      (∀ X, ¬ E (bush (d+1)) X → ¬ E V X →
        3 ≤ (tree (c X)).n ∧ (tree (c X)).n ≤ X.n + 2*d) ∧
      (∀ X Y, ¬ E (bush (d+1)) X → ¬ E V X →
        ¬ E (bush (d+1)) Y → ¬ E V Y →
        E (tree (c X)) (tree (c Y)) → E X Y) := by
  rcases h with rfl|rfl|rfl
  · obtain ⟨c,s,t⟩ := simple d false
    refine ⟨c,?_,t⟩
    intro X l m
    rw [s _ l m]
    have := X.nonempty
    omega
  · obtain ⟨c,s,t⟩ := simple d true
    refine ⟨c,?_,t⟩
    intro X l m
    rw [s _ l m]
    have := X.nonempty
    omega
  · refine ⟨oneFork,?_,fun _ _ _ a _ b => oneReflect a b⟩
    intro X _ m
    rw [onePrice m]
    have := X.nonempty
    omega

private theorem active (ok : Input n (graft (n+1) V) (node f)) :
    ∃ X, E (node f) (graft (n+1) X) ∧ E (graft (n+1) X) (node f) ∧
      ¬ E (bush (n+2+1)) X ∧ ¬ E V X := by
  obtain ⟨X,l,r⟩ := oneArm ok.2.1
  refine ⟨X,l,r,?_,?_⟩
  · have a : E X (graft (n+1) X) := by
      simpa [graft,arms] using child (arms (n+1) X) (0 : Fin (n+2))
    exact fun h => ok.1 (ProfileTrees.law.trans h (ProfileTrees.law.trans a r))
  exact fun h => ok.2.2 (ProfileTrees.law.trans (MixedWarm.extend h) r)

theorem terminal (hn : 5 ≤ n)
    (h : V = chain 3 ∨ V = up (bush 2) ∨ V = fork tip (chain 1)) :
    Nonempty (Terminal n (graft (n+1) V)) := by
  classical
  obtain ⟨c,price,back⟩ := payload (n+2) (by omega) h
  have take (f : Fin (n+2) → Tree 1) :
      ∃ X, Input n (graft (n+1) V) (node f) →
        E (node f) (graft (n+1) X) ∧ E (graft (n+1) X) (node f) ∧
        ¬ E (bush (n+2+1)) X ∧ ¬ E V X := by
    by_cases good : Input n (graft (n+1) V) (node f)
    · obtain ⟨X,p⟩ := active good
      exact ⟨X,fun _ => p⟩
    exact ⟨tip,fun h => (good h).elim⟩
  choose a spec using take
  refine ⟨⟨fun f => c (a f),?_,?_⟩⟩
  · intro f ok
    obtain ⟨_,r,l,m⟩ := spec f ok
    obtain ⟨big,fee⟩ := price _ l m
    have low : ¬ E (bush 7) (tree (c (a f))) := fun e =>
      StarWarm.combLow _ (ProfileTrees.law.trans (StarWarm.more (by decide)) e)
    refine ⟨Inside.combSafe hn _,PairStart.graftBig (by omega) big low,?_⟩
    have s := ProfileTrees.mono r
    change (graft (n+1) (tree (c (a f)))).n ≤ 4*(node f).n
    rw [StarWarm.price] at s ⊢
    omega
  intro f g u v e
  obtain ⟨l,_,p,q⟩ := spec f u
  obtain ⟨_,r,b,d⟩ := spec g v
  have sub := back _ _ p q b d (StarWarm.reflect e)
  exact ProfileTrees.law.trans l (ProfileTrees.law.trans (MixedWarm.extend sub) r)

#print axioms noAbove
#print axioms oneArm
#print axioms payload
#print axioms terminal
end TreeThree.AfterSpikeCode
end
