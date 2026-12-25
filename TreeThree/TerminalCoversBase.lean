import TreeThree.SectorMain

/-! Local extensions at low degree. Raising the shortest child of a
branching root preserves absence of a sufficiently large unary pattern. -/
noncomputable section
namespace TreeThree.AfterSpike.Terminal
open TreeResearch
open ProfileTrees (E)
open RayShape (node project child tipIn up upIn upSize bush)
open StarWarm (J graft arms leaves)
open PairStart (Big)
open MarkedCut (mid)
open SecondLift (Ext upExt extra extraExt raised raiseChild branchDive degreeDistinct)
variable {n d e : Nat} {f : Fin d → Tree 1} {g : Fin e → Tree 1} {A T X V : Tree 1}

def Room (n : Nat) (T : Tree 1) := mid (n+1) T ∧ Free n T

def Grow (n : Nat) (A T V : Tree 1) := Ext T V ∧ Room n V ∧ ¬ E A V

theorem Room.copy (r : Room n T) (l : E T V) (u : E V T) : Room n V :=
  ⟨⟨ProfileTrees.law.trans r.1.1 l,
    fun m => r.1.2 (ProfileTrees.law.trans m u)⟩,
   fun m => r.2.1 (ProfileTrees.law.trans m u),
   fun m => r.2.2 (ProfileTrees.law.trans m u)⟩

theorem Room.upward (r : Room n T) : Room n (up T) :=
  ⟨⟨ProfileTrees.law.trans r.1.1 (upIn _),
    fun m => r.1.2 (branchDive (by omega : 2 ≤ n+3) m)⟩,
   fun m => r.2.1 (branchDive (by omega : 2 ≤ n+2) m),
   fun m => r.2.2 (branchDive (by omega : 2 ≤ n+2) m)⟩

theorem Room.lower (r : Room n (up T)) : Room n T :=
  ⟨⟨branchDive (by omega : 2 ≤ n+2) r.1.1,
    fun m => r.1.2 (ProfileTrees.law.trans m (upIn _))⟩,
   fun m => r.2.1 (ProfileTrees.law.trans m (upIn _)),
   fun m => r.2.2 (ProfileTrees.law.trans m (upIn _))⟩

theorem denyExtra (lt : d+1 < e) (no : ¬ E (node g) (node f)) :
    ¬ E (node g) (node (extra f)) := by
  intro m
  obtain ⟨i,hit⟩ := Inside.down lt m
  apply no
  cases i using Fin.cases with
  | zero => exact ProfileTrees.law.trans hit (tipIn _)
  | succ i => exact ProfileTrees.law.trans hit (child f i)

theorem denyRaised (lt : d < e) (no : ¬ E (node g) (node f)) (i : Fin d) :
    ¬ E (node g) (node (raiseChild f i)) := by
  intro m
  obtain ⟨j,hit⟩ := Inside.down lt m
  apply no
  apply ProfileTrees.law.trans _ (child f j)
  unfold raiseChild at hit
  split at hit
  · exact branchDive (by omega) hit
  exact hit

theorem Room.extraTip (r : Room n (node f)) (lt : d+1 < n+2) :
    Room n (node (extra f)) :=
  ⟨⟨ProfileTrees.law.trans r.1.1 (extraExt f).1,
    denyExtra (by omega : d+1 < n+3) r.1.2⟩,
    denyExtra lt r.2.1,denyExtra lt r.2.2⟩

theorem Room.raiseOne (r : Room n (node f)) (lt : d < n+2) (i : Fin d) :
    Room n (node (raiseChild f i)) :=
  ⟨⟨ProfileTrees.law.trans r.1.1 (SecondLift.raised f i).1,
    denyRaised (by omega : d < n+3) r.1.2 i⟩,
    denyRaised lt r.2.1 i,denyRaised lt r.2.2 i⟩

theorem shortRaise (many : 2 ≤ d) (miss : ¬ E (up A) (node f))
    (sz : (node f).n ≤ 2*A.n-2) :
    ∃ i : Fin d, ¬ E (up A) (node (raiseChild f i)) := by
  obtain ⟨i,_,small⟩ := Finset.exists_min_image Finset.univ (fun j => (f j).n)
    ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  obtain ⟨k,ne⟩ := SecondLift.other many i
  have low := small k (Finset.mem_univ _)
  have pair := SecondLift.twoSizes (f:=f) ne
  have low (j : Fin d) : ¬ E A (raiseChild f i j) := by
    unfold raiseChild
    split
    · next h =>
        subst j
        exact StarWarm.noSmall (by rw [upSize]; omega)
    intro h
    exact miss (RayShape.align (fun _ => j) (fun {_ _} _ => Subsingleton.elim _ _) (fun _ => h))
  refine ⟨i,fun m => ?_⟩
  rcases project m with ⟨p,_,s⟩|⟨j,q⟩
  · exact low (p 0) (s 0)
  exact low j (ProfileTrees.law.trans (upIn _) q)

theorem branchAlt (lo : 2 ≤ T.n) (small : T.n ≤ 2*A.n-2)
    (ok : ¬ E (bush 3) T) (miss : ¬ E (up A) T) :
    ∃ V, Ext T V ∧ ¬ E (bush 3) V ∧ ¬ E (up T) V ∧ ¬ E (up A) V := by
  obtain ⟨d,f,l,r,sz⟩ := RayShape.split T
  have pos := SecondLift.positive (show 2 ≤ (node f).n by omega)
  have width : d ≤ 2 := by
    by_contra! bad
    exact ok (ProfileTrees.law.trans (RayShape.anyBush f bad) r)
  have b : ¬ E (bush 3) (node f) := fun h => ok (ProfileTrees.law.trans h r)
  have m : ¬ E (up A) (node f) := fun h => miss (ProfileTrees.law.trans h r)
  by_cases h : 2 ≤ d
  · obtain ⟨i,avoid⟩ := shortRaise h m (by omega)
    have ext := (SecondLift.raised f i).change l sz
    exact ⟨_,ext,denyRaised (by omega : d < 3) b i,
      degreeDistinct (by omega : 1 < d) ((upExt T).2.trans ext.2.symm),avoid⟩
  have ext := (extraExt f).change l sz
  refine ⟨_,ext,denyExtra (by omega : d+1 < 3) b,
    degreeDistinct (by omega : 1 < d+1) ((upExt T).2.trans ext.2.symm),fun u => ?_⟩
  have := SecondLift.extraDegree (g:=fun _ : Fin 1 => A) m u
  omega

theorem widths (r : Room n (node f)) (sz : (node f).n ≤ n+10) :
    d=n+2 ∨ d ≤ 7 := by
  rcases project r.1.1 with ⟨p,inj,_⟩|⟨j,h⟩
  · have le : n+2 ≤ d := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
    left
    by_contra ne
    exact r.1.2 (RayShape.anyBush f (by omega))
  have cost := ProfileTrees.mono h
  change (J (n+1)).n ≤ _ at cost
  rw [UnaryWarm.jSize] at cost
  have comp : ∑ i : Fin d, ((if i = j then n+3 else 0) + 1) ≤ ∑ i, (f i).n := by
    apply Finset.sum_le_sum
    intro i _
    by_cases e : i = j
    · subst i
      simp
      omega
    simpa [e] using (f i).nonempty
  simp [Finset.sum_add_distrib] at comp
  rw [RayShape.total] at sz
  omega

#print axioms Room.copy
#print axioms Room.upward
#print axioms Room.lower
#print axioms denyExtra
#print axioms denyRaised
#print axioms Room.extraTip
#print axioms Room.raiseOne
#print axioms shortRaise
#print axioms branchAlt
#print axioms widths
end TreeThree.AfterSpike.Terminal
end
