import TreeThree.InsideMarkers

/-! Recursive code for the two covers obtained by lengthening or
forking one arm. Encode a leaf by the three-child star and stop at
the first maximum-degree vertex on each branch. Its binary comb
records all child sizes in the chosen enumeration. -/
noncomputable section
namespace TreeThree.InsideRay
open TreeResearch Inside
open ProfileTrees (E)
open RayShape (node align project child smaller tip tipIn bush bushSize up ray anyBush)
open StarWarm (graft arms high more)
open InsideTerminal (terminal)
variable {m n : Nat} {b : Bool} {T U V X Y : Tree 1}

private inductive Code (n : Nat) (b : Bool) : Tree 1 → Tree 1 → Prop where
  | leaf {T} (small : E T tip) : Code n b T (bush 3)
  | stop {T} {f : Fin (n+2) → Tree 1}
      (miss : ¬ E (graft (n+1) (ray (!b) 3)) (node f))
      (l : E T (node f)) (r : E (node f) T) : Code n b T (terminal f)
  | branch {m T} {f g : Fin m → Tree 1} (pos : 0 < m) (low : m < n+2)
      (l : E T (node f)) (r : E (node f) T) (next : ∀ i, Code n b (f i) (g i)) :
      Code n b T (node g)

private theorem Code.has (hn : 5 ≤ n) (a : Code n b T U) : E (bush 3) U := by
  induction a with
  | leaf => exact ProfileTrees.law.refl _
  | stop => exact ProfileTrees.law.trans (more (by omega)) (high _ _)
  | @branch m _ _ g pos _ _ _ _ ih =>
    exact ProfileTrees.law.trans (ih ⟨0,pos⟩) (child g _)

private theorem above {g : Fin m → Tree 1} (pos : 0 < m) (h : ∀ i, E (bush 3) (g i)) :
    E (up (bush 3)) (node g) :=
  align (fun _ => ⟨0,pos⟩) (fun {_ _} _ => Subsingleton.elim _ _) (fun _ => h _)

private theorem noAbove (f : Fin (n+2) → Tree 1) : ¬ E (up (bush 3)) (terminal f) := by
  have dive {i} (e : E (bush 3) (arms (n+1) (CombLevels.tree (InsideTerminal.word f)) i)) :
      False := by
    cases i using Fin.cases with
    | zero => exact StarWarm.combLow _ e
    | succ _ =>
      exact StarWarm.combLow (InsideTerminal.word f) (ProfileTrees.law.trans e (tipIn _))
  intro e
  rcases project e with ⟨_,_,s⟩|⟨_,a⟩
  · exact dive (s 0)
  exact dive (ProfileTrees.law.trans (RayShape.upIn _) a)

private theorem Code.reflect (hn : 5 ≤ n) (v : Code n b Y V) (u : Code n b X U)
    (e : E U V) : E X Y := by
  induction v generalizing X U with
  | leaf =>
    cases u with
    | leaf sm => exact ProfileTrees.law.trans sm (tipIn _)
    | stop =>
      have z := ProfileTrees.mono e
      rw [InsideTerminal.fee,bushSize] at z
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
        (ProfileTrees.law.trans (InsideTerminal.back b avoid miss e) tgt)
    | branch pos _ _ _ next =>
      exact (noAbove g (ProfileTrees.law.trans (above pos (fun i => (next i).has hn)) e)).elim
  | @branch m Y f g _ low _ tgt _ ih =>
    have dive {j} (a : Code n b X U) (h : E U (g j)) : E X Y :=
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

private theorem Code.fee (a : Code n b T U) : U.n ≤ 4*T.n := by
  induction a with
  | @leaf T _ =>
    rw [bushSize]
    have := T.nonempty
    omega
  | @stop T f _ _ tgt =>
    have z := ProfileTrees.mono tgt
    have h := ProfileTrees.mono (anyBush f le_rfl)
    rw [bushSize] at h
    rw [InsideTerminal.fee]
    omega
  | @branch m T f g _ _ _ tgt _ ih =>
    apply le_trans _ (Nat.mul_le_mul_left _ (ProfileTrees.mono tgt))
    have h : (∑ i, (g i).n) ≤ 4 * (∑ i, (f i).n) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => ih i
    rw [RayShape.total,RayShape.total,Nat.mul_add,Nat.mul_one]
    omega

private theorem Code.clear (hn : 5 ≤ n) (a : Code n b T U) : Clear n U := by
  induction a with
  | leaf =>
    apply Clear.small
    · exact StarWarm.noSmall (by rw [bushSize,UnaryWarm.jSize]; omega)
    exact StarWarm.noSmall (by rw [bushSize,UnaryWarm.bSize]; omega)
  | stop => exact Clear.terminal hn _
  | branch _ low _ _ _ ih => exact Clear.node low ih

private theorem build (low : ¬ E (bush (n+3)) T)
    (miss : ¬ E (graft (n+1) (ray (!b) 3)) T) : ∃ U, Code n b T U := by
  generalize size : T.n = z
  induction z using Nat.strong_induction_on generalizing T with
  | h z ih =>
    obtain ⟨m,f,l,r,s⟩ := RayShape.split T
    have avoid : ¬ E (graft (n+1) (ray (!b) 3)) (node f) :=
      fun e => miss (ProfileTrees.law.trans e r)
    have cap : ¬ E (bush (n+3)) (node f) := fun e => low (ProfileTrees.law.trans e r)
    have bound : m < n+3 := lt_of_not_ge fun h => cap (anyBush f h)
    by_cases full : m=n+2
    · subst m
      exact ⟨_,.stop avoid l r⟩
    by_cases zero : m=0
    · subst m
      exact ⟨_,.leaf (TrioNext.reverse (tipIn _) (by rw [s,RayShape.total]; simp))⟩
    have all (i : Fin m) : ∃ U, Code n b (f i) U := by
      apply ih (f i).n (by have := smaller f i; omega) _ _ rfl
      · exact fun e => cap (ProfileTrees.law.trans e (child f i))
      exact fun e => avoid (ProfileTrees.law.trans e (child f i))
    choose g good using all
    exact ⟨_,.branch (by omega) (by omega) l r good⟩

/-- On each of the two avoidance classes the code reflects embeddings,
avoids the opening markers and guard, and costs at most four times the input. -/
theorem compile (hn : 5 ≤ n) (b : Bool) : Coding n (graft (n+1) (ray (!b) 3)) := by
  classical
  have all (T : Tree 1) : ∃ U, PairStart.Big (n+1) T →
      ¬ E (graft (n+1) (ray (!b) 3)) T → Code n b T U := by
    by_cases h : PairStart.Big (n+1) T ∧ ¬ E (graft (n+1) (ray (!b) 3)) T
    · obtain ⟨U,a⟩ := build h.1.1.2 h.2
      exact ⟨U,fun _ _ => a⟩
    exact ⟨tip,fun p l => (h ⟨p,l⟩).elim⟩
  choose f ok using all
  refine ⟨f,?_,fun T V p a q l => Code.reflect hn (ok V q l) (ok T p a)⟩
  intro T p a
  exact ⟨(ok T p a).clear hn,(ok T p a).fee⟩

#print axioms compile
end TreeThree.InsideRay
end
