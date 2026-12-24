import TreeThree.FanBase
import TreeThree.FanTestsRuns

/-! Local exclusions for one d-ary site with j nonleaf children. -/
namespace TreeThree.FanCut
open NativeBranches (Enters forcedDive constructorLaw graft)
open NativeComb (Mono leaf push ident compose leafAt)
open CompilerMarkers (pair pairKids marker embSize)
open MarkerRank (stem unary)
open BinSaturation (pattern)
variable {d j n a b c : Nat} {X Y : Mono} {f : Fin d → Mono}

private theorem atLeaf (hd : 0 < d) : ¬ Enters (graft 0 f) leaf := by
  intro e
  obtain ⟨i,_⟩ := forcedDive _ _ f (Fin.elim0 (α:=Mono)) hd e
  exact i.elim0

private theorem pastFork (hd : 2 < d) (e : Enters (graft 0 f) (push true X)) :
    Enters (graft 0 f) X := by
  obtain ⟨i,h⟩ := forcedDive _ _ f (NativeComb.arms true X) hd e
  unfold NativeComb.arms at h
  split at h
  · exact h
  · exact (atLeaf (by omega) h).elim

private theorem pastStem (hd : 2 < d) (e : Enters (graft 0 f) (stem a X)) :
    Enters (graft 0 f) X := by
  induction a with
  | zero => exact e
  | succ a ih =>
    obtain ⟨_,h⟩ := forcedDive _ _ f (fun _ : Fin 1 => stem a X) (by omega) e
    exact ih h

theorem testPast (hd : 2 < d) (e : Enters (graft 0 f) (pattern a b c X)) :
    Enters (graft 0 f) X :=
  pastStem (a:=c) hd (pastFork hd (pastStem (a:=b) hd (pastFork hd (pastStem (a:=a) hd e))))

theorem testLeaf (hd : 2 < d) : ¬ Enters (graft 0 f) (pattern a b c leaf) :=
  fun e => atLeaf (by omega) (testPast hd e)

private theorem edgePattern (a b c : Nat) : Enters edge (pattern a b c leaf) := by
  apply compose _ (MarkerRank.intoStem a _)
  apply (constructorLaw ..).mpr
  exact Or.inl ⟨rfl,fun _ => (0 : Fin 2),fun i k _ => Subsingleton.elim i k,fun _ => leafAt _⟩

private theorem noArms (hd : 2 < d) (h : ¬ Enters (graft 0 f) X) (i : Fin n) :
    ¬ Enters (graft 0 f) (arms n j X i) := by
  unfold arms
  split
  · exact h
  split
  · intro e
    obtain ⟨_,z⟩ := forcedDive _ _ f (fun _ : Fin 1 => leaf) (by omega) e
    exact atLeaf (by omega) z
  · exact atLeaf (by omega)

private theorem noEdge (hd : 2 < d) : ¬ Enters (graft 0 f) edge := by
  intro e
  obtain ⟨_,z⟩ := forcedDive _ _ f (fun _ : Fin 1 => leaf) (by omega) e
  exact atLeaf (by omega) z

private theorem tooMany (hd : 7 ≤ d) (hj : 2 ≤ j)
    (hx : ¬ Enters (D d (j+1)) X) (lt : j < d) :
    ¬ Enters (D d (j+1)) (crown d j X) := by
  intro e
  rcases (constructorLaw ..).mp e with ⟨_,g,inj,kids⟩|⟨i,dive⟩
  · let a : Fin (j+1) → Fin d := Fin.castLE lt
    have hit (i : Fin (j+1)) : (g (a i)).val < j := by
      by_contra h
      have l : (a i).val < j+1 := i.isLt
      have p := kids (a i)
      have nz : (g (a i)).val ≠ 0 := by omega
      have s : Enters edge leaf := by
        by_cases z : (a i).val = 0 <;> simpa [arms,z,l,nz,h] using p
      have small : 2 ≤ 1 := embSize s
      omega
    let k (i : Fin (j+1)) : Fin j := ⟨(g (a i)).val, hit i⟩
    have one (s t : Fin (j+1)) (eq : k s = k t) : s = t :=
      Fin.ext (congrArg (@Fin.val d) (inj (a s) (a t) (Fin.ext (congrArg (@Fin.val j) eq))))
    have := NativeChildren.finiteInjection k one
    omega
  · exact noArms (j:=j) (by omega) hx i dive

private theorem rootLevel (hd : 7 ≤ d) (hj : 2 ≤ j) (hx : Enters edge X)
    (small : ∀ {n}, 2 < n → ∀ g : Fin n → Mono, ¬ Enters (graft 0 g) X) :
    Level d j (crown d j X) := by
  refine ⟨⟨?_,tooMany hd hj (small (n:=d) (by omega) _)⟩,?_⟩
  · intro e
    obtain ⟨i,h⟩ := forcedDive 0 0 (fun _ : Fin (d+1) => leaf) (arms d j X) (by omega) e
    exact noArms (by omega) (small (n:=d+1) (by omega) _) i h
  · apply (constructorLaw ..).mpr
    refine Or.inl ⟨rfl,id,fun _ _ h => h,?_⟩
    intro i
    by_cases z : i.val=0
    · simpa [arms,z] using hx
    · simp only [id,arms,z,if_false]
      exact ident _

theorem dLevel (hd : 7 ≤ d) (hj : 2 ≤ j) (_le : j ≤ d) : Level d j (D d j) :=
  rootLevel hd hj (ident edge) (fun lt _ => noEdge lt)

theorem testRootLevel (hd : 7 ≤ d) (hj : 2 ≤ j) (a b c : Nat) :
    Level d j (crown d j (pattern a b c leaf)) :=
  rootLevel hd hj (edgePattern ..) (fun lt _ => testLeaf lt)

theorem testRootReflect {x y z : Nat} (hd : 7 ≤ d)
    (e : Enters (crown d j (pattern a b c leaf)) (crown d j (pattern x y z leaf))) :
    a ≤ x ∧ b ≤ y ∧ c ≤ z := by
  rcases (constructorLaw ..).mp e with ⟨_,g,_,kids⟩|⟨i,dive⟩
  · let i : Fin d := ⟨0,by omega⟩
    have h : Enters (pattern a b c leaf) (arms d j (pattern x y z leaf) (g i)) := kids i
    unfold arms at h
    split at h
    · exact patternReflect h
    have sz := patternCost a b c leaf
    split at h
    · have l : (pattern a b c leaf).nodes.length ≤ 2 := embSize h
      omega
    · have l : (pattern a b c leaf).nodes.length ≤ 1 := embSize h
      omega
  · exact (noArms (j:=j) (by omega) (testLeaf (by omega)) i dive).elim

private theorem allSmall {m : Nat} {g : Fin m → Nat} (l : List (Fin m))
    (small : ∀ i, g i ≤ 2) : (l.map g).sum ≤ 2*l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons]
    have := small i
    omega

theorem testCrownSize (hd : 7 ≤ d) (j : Nat) (X : Mono) :
    (crown d j X).nodes.length ≤ 2*d+X.nodes.length := by
  cases d with
  | zero => omega
  | succ n =>
    rw [crown,MarkerRank.sizeGraft,List.finRange_succ,List.map_cons,List.sum_cons,List.map_map]
    let f (i : Fin n) := (arms (n+1) j X i.succ).nodes.length
    have h := allSmall (g:=f) (List.finRange n) (by
      intro i
      simp only [f,arms,Fin.val_succ,Nat.succ_ne_zero,if_false]
      split <;> decide)
    rw [List.length_finRange] at h
    change 1+(X.nodes.length+((List.finRange n).map f).sum) ≤ _
    omega

#print axioms testPast
#print axioms testLeaf
#print axioms dLevel
#print axioms testRootLevel
#print axioms testRootReflect
#print axioms testCrownSize
end TreeThree.FanCut
