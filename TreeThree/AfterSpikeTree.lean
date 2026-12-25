import TreeThree.AfterSpikeCodeTerminal

/-! Extend any terminal encoder to the entire restricted class.
A coded ordinary branch contains a three-child star strictly below
the root, which separates it from a terminal. -/
noncomputable section
namespace TreeThree.AfterSpikeCode
open TreeResearch Inside
open ProfileTrees (E)
open RayShape (node align project child smaller tip tipIn bush bushSize up anyBush)
open StarWarm (graft high more B J)
open PairStart (Big)
open CombLevels (tree)
variable {m n : Nat} {C T U V X Y : Tree 1} {a : Terminal n C}

private inductive Code {n : Nat} {C : Tree 1} (a : Terminal n C) : Tree 1 → Tree 1 → Prop where
  | leaf {T} (small : E T tip) : Code a T (bush 3)
  | stop {T} {f : Fin (n+2) → Tree 1}
      (miss : Input n C (node f))
      (l : E T (node f)) (r : E (node f) T) : Code a T (graft (n+1) (tree (a.word f)))
  | branch {m T} {f g : Fin m → Tree 1} (pos : 0 < m) (low : m < n+2)
      (l : E T (node f)) (r : E (node f) T) (next : ∀ i, Code a (f i) (g i)) :
      Code a T (node g)

private theorem Code.has (hn : 5 ≤ n) (u : Code a T U) : E (bush 3) U := by
  induction u with
  | leaf => exact ProfileTrees.law.refl _
  | stop => exact ProfileTrees.law.trans (more (by omega)) (high _ _)
  | @branch m _ _ g pos _ _ _ _ ih =>
    exact ProfileTrees.law.trans (ih ⟨0,pos⟩) (child g _)

private theorem above {g : Fin m → Tree 1} (pos : 0 < m) (h : ∀ i, E (bush 3) (g i)) :
    E (up (bush 3)) (node g) :=
  align (fun _ => ⟨0,pos⟩) (fun {_ _} _ => Subsingleton.elim _ _) (fun _ => h _)

private theorem Code.reflect (hn : 5 ≤ n) (v : Code a Y V) (u : Code a X U)
    (e : E U V) : E X Y := by
  induction v generalizing X U with
  | leaf =>
    cases u with
    | leaf sm => exact ProfileTrees.law.trans sm (tipIn _)
    | stop =>
      have z := ProfileTrees.mono e
      rw [StarWarm.price,bushSize] at z
      omega
    | branch pos _ _ _ next =>
      have z := ProfileTrees.mono (ProfileTrees.law.trans (above pos (fun i => (next i).has hn)) e)
      rw [RayShape.upSize] at z
      omega
  | @stop _ g miss _ tgt =>
    cases u with
    | leaf sm => exact ProfileTrees.law.trans sm (tipIn _)
    | stop avoid src _ =>
      exact ProfileTrees.law.trans src
        (ProfileTrees.law.trans (a.back _ _ avoid miss e) tgt)
    | branch pos _ _ _ next =>
      exact (noAbove n (a.word g) (ProfileTrees.law.trans (above pos (fun i => (next i).has hn)) e)).elim
  | @branch m Y f g _ low _ tgt _ ih =>
    have dive {j} (a : Code a X U) (h : E U (g j)) : E X Y :=
      ProfileTrees.law.trans (ih j a h) (ProfileTrees.law.trans (child f j) tgt)
    cases u with
    | leaf sm => exact ProfileTrees.law.trans sm (tipIn _)
    | stop miss l r =>
      obtain ⟨j,z⟩ := down low e
      exact dive (.stop miss l r) z
    | branch pos lt src r next =>
      rcases project e with ⟨p,inj,t⟩|⟨j,z⟩
      · exact ProfileTrees.law.trans src (ProfileTrees.law.trans
          (align p inj (fun i => ih (p i) (next i) (t i))) tgt)
      exact dive (.branch pos lt src r next) z

private theorem Code.fee (u : Code a T U) : U.n ≤ 4*T.n := by
  induction u with
  | @leaf T _ =>
    rw [bushSize]
    have := T.nonempty
    omega
  | @stop T f miss _ tgt =>
    exact (a.good f miss).2.2.trans (Nat.mul_le_mul_left _ (ProfileTrees.mono tgt))
  | @branch m T f g _ _ _ tgt _ ih =>
    apply le_trans _ (Nat.mul_le_mul_left _ (ProfileTrees.mono tgt))
    have h : (∑ i, (g i).n) ≤ 4 * (∑ i, (f i).n) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => ih i
    rw [RayShape.total,RayShape.total,Nat.mul_add,Nat.mul_one]
    omega

private theorem Code.safe (hn : 5 ≤ n) (u : Code a T U) : Safe n U := by
  induction u with
  | leaf =>
    have q : Clear n (bush 3) := Clear.small
      (StarWarm.noSmall (by rw [bushSize,UnaryWarm.jSize]; omega))
      (StarWarm.noSmall (by rw [bushSize,UnaryWarm.bSize]; omega))
    exact ⟨q.1,q.2.1⟩
  | stop miss => exact (a.good _ miss).1
  | branch _ low _ _ _ ih => exact Safe.node low ih

private theorem Code.large (hn : 5 ≤ n) (u : Code a T U) (hit : E (J (n+1)) T) :
    Big (n+1) U := by
  induction u with
  | leaf sm =>
    have e := ProfileTrees.mono (ProfileTrees.law.trans hit sm)
    rw [UnaryWarm.jSize,RayShape.tipSize] at e
    omega
  | stop miss => exact (a.good _ miss).2.1
  | @branch m _ f g _ low l _ next ih =>
    obtain ⟨i,e⟩ := down low (ProfileTrees.law.trans hit l)
    have h := ih i e
    exact ⟨⟨ProfileTrees.law.trans h.1.1 (child g i),
      (Safe.node low (fun j => (next j).safe hn)).1⟩,lt_trans h.2 (smaller g i)⟩

theorem Input.sub (h : Input n C T) (e : E X T) : Input n C X :=
  ⟨fun v => h.1 (ProfileTrees.law.trans v e),fun v => h.2.1 (ProfileTrees.law.trans v e),
    fun v => h.2.2 (ProfileTrees.law.trans v e)⟩

private theorem build (a : Terminal n C) (h : Input n C T) : ∃ U, Code a T U := by
  generalize size : T.n = z
  induction z using Nat.strong_induction_on generalizing T with
  | h z ih =>
    obtain ⟨m,f,l,r,s⟩ := RayShape.split T
    have cap := h.sub r
    have bound : m < n+3 := lt_of_not_ge fun v => cap.1 (anyBush f v)
    by_cases full : m=n+2
    · subst m
      exact ⟨_,.stop cap l r⟩
    by_cases zero : m=0
    · subst m
      exact ⟨_,.leaf (TrioNext.reverse (tipIn _) (by rw [s,RayShape.total]; simp))⟩
    have all (i : Fin m) : ∃ U, Code a (f i) U :=
      ih (f i).n (by have := smaller f i; omega) (cap.sub (child f i)) rfl
    choose g good using all
    exact ⟨_,.branch (by omega) (by omega) l r good⟩

private theorem chooseCode (a : Terminal n C) :
    ∃ f : Tree 1 → Tree 1, ∀ T, Input n C T → Code a T (f T) := by
  classical
  have all (T : Tree 1) : ∃ U, Input n C T → Code a T U := by
    by_cases h : Input n C T
    · obtain ⟨U,b⟩ := build a h
      exact ⟨U,fun _ => b⟩
    exact ⟨tip,fun p => (h p).elim⟩
  choose f ok using all
  exact ⟨f,ok⟩

theorem compile (hn : 5 ≤ n) (a : Terminal n C) :
    ∃ f : Tree 1 → Tree 1,
      (∀ T, Input n C T → Safe n (f T) ∧ (f T).n ≤ 4*T.n ∧
        (E (J (n+1)) T → Big (n+1) (f T))) ∧
      ∀ T V, Input n C T → Input n C V → E (f T) (f V) → E T V := by
  obtain ⟨f,ok⟩ := chooseCode a
  refine ⟨f,?_,fun T V p q => Code.reflect hn (ok V q) (ok T p)⟩
  intro T p
  exact ⟨(ok T p).safe hn,(ok T p).fee,(ok T p).large hn⟩

private theorem Code.omits (hn : 5 ≤ n) {W : Tree 1}
    (avoid : ∀ f, Input n C (node f) →
      ¬ E (graft (n+1) W) (graft (n+1) (tree (a.word f))))
    (u : Code a T U) : ¬ E (graft (n+1) W) U := by
  induction u with
  | leaf => exact StarWarm.noSmall (by rw [bushSize,StarWarm.price]; omega)
  | stop miss => exact avoid _ miss
  | branch _ low _ _ _ ih =>
    intro e
    obtain ⟨i,b⟩ := down low e
    exact ih i b

/-- A further forbidden graft is absent everywhere if it is absent
at each terminal. This version allows a second level of coding. -/
theorem compileOmitting (hn : 5 ≤ n) (a : Terminal n C) {W : Tree 1}
    (avoid : ∀ f, Input n C (node f) →
      ¬ E (graft (n+1) W) (graft (n+1) (tree (a.word f)))) :
    ∃ f : Tree 1 → Tree 1,
      (∀ T, Input n C T → Safe n (f T) ∧ ¬ E (graft (n+1) W) (f T) ∧
        (f T).n ≤ 4*T.n) ∧
      ∀ T V, Input n C T → Input n C V → E (f T) (f V) → E T V := by
  obtain ⟨f,ok⟩ := chooseCode a
  refine ⟨f,?_,fun T V p q => Code.reflect hn (ok V q) (ok T p)⟩
  intro T p
  exact ⟨(ok T p).safe hn,(ok T p).omits hn avoid,(ok T p).fee⟩

#print axioms Input.sub
#print axioms compile
#print axioms compileOmitting
end TreeThree.AfterSpikeCode
end
