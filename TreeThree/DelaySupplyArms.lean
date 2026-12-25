import TreeThree.DelayHigh
import TreeThree.SecondLiftNode
import TreeThree.AfterSpikeList
import TreeThree.AfterSpikeWarm

/-! Two incomparable immediate extensions retaining both omissions. -/
noncomputable section
namespace TreeThree.AfterSpike
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (node project child align tip tipIn chain bush up upIn upSize edge)
open StarWarm (B J graft arms leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open MixOrder (Both)
open PairStart (Big row)
open StrictSeeds (spike)
open Inside (m0 markerSizes)
variable {n d s : Nat} {A T V W : Tree 1}

def NextArm (n : Nat) (A T : Tree 1) :=
  Big (n+1) T ∧ Free n T ∧ E A T ∧ T.n = A.n+1

theorem unaryArm (hn : 5 ≤ n) (a : Small n A) : NextArm n A (up A) := by
  refine ⟨⟨JointWarm.Middle.raise (by omega) a.1.1,
    by rw [upSize]; have := a.1.2; omega⟩,
    ⟨fun e => a.2.1.1 (SecondLift.branchDive (by omega : 2 ≤ n+2) e),
      fun e => a.2.1.2 (SecondLift.branchDive (by omega : 2 ≤ n+2) e)⟩,
      upIn _,by rw [upSize]; omega⟩

private theorem narrowRoot {f : Fin d → Tree 1} {j : Fin d}
    (hit : E (J (n+1)) (f j)) (c : (node f).n ≤ n+7) : d ≤ 4 := by
  have cost := ProfileTrees.mono hit
  rw [jSize] at cost
  have comp : ∑ i : Fin d, ((if i = j then n+3 else 0) + 1) ≤ ∑ i, (f i).n := by
    apply Finset.sum_le_sum
    intro i _
    by_cases e : i = j
    · subst i
      simp
      omega
    simpa [e] using (f i).nonempty
  simp [Finset.sum_add_distrib] at comp
  rw [RayShape.total] at c
  omega

theorem branchArm (hn : 5 ≤ n) (a : Small n A) :
    ∃ T, NextArm n A T ∧ ¬ E (up A) T := by
  obtain ⟨d,f,l,r,c⟩ := RayShape.split A
  have low := a.1.2
  have hi := a.2.2
  rcases project (ProfileTrees.law.trans a.1.1.1 l) with ⟨p,inj,_⟩|⟨j,h⟩
  · have le : n+2 ≤ d := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
    have z : d = n+2 := by
      by_contra ne
      exact a.1.1.2 (ProfileTrees.law.trans (RayShape.anyBush f (by omega)) r)
    subst d
    obtain ⟨X,h,b⟩ := singleArm (f:=f) (fun e => a.2.1.1 (ProfileTrees.law.trans e r))
    have price := Nat.le_antisymm (ProfileTrees.mono h) (ProfileTrees.mono b)
    rw [StarWarm.price] at price
    have sz : (graft (n+1) (up X)).n = A.n+1 := by rw [StarWarm.price,upSize]; omega
    refine ⟨graft (n+1) (up X),
      ⟨PairStart.graftBig (by omega) (by rw [upSize]; omega)
          (StarWarm.smallNo (by rw [upSize]; omega)),
        ⟨OneSpare.noTwo (by simp) (StarWarm.smallNo (by rw [upSize]; omega)),?_⟩,
        ProfileTrees.law.trans (ProfileTrees.law.trans l b) (MixedWarm.extend (upIn _)),sz⟩,
        SecondLift.degreeDistinct (by omega : 1 < n+2) ((SecondLift.upExt A).2.trans sz.symm)⟩
    intro e
    have u := StarWarm.reflect e
    apply a.2.1.2
    exact ProfileTrees.law.trans (MixedWarm.extend (SecondLift.branchDive (by decide : 2 ≤ 3) u))
      (ProfileTrees.law.trans h r)
  have sm := narrowRoot h (by omega)
  have pos := j.isLt
  have ext := SecondLift.extraExt f
  have sub := ProfileTrees.law.trans l ext.1
  have sz : (node (SecondLift.extra f)).n = A.n+1 := by rw [ext.2]; omega
  have keep {k : Nat} {g : Fin k → Tree 1} (lt : d+1 < k)
      (no : ¬ E (node g) A) : ¬ E (node g) (node (SecondLift.extra f)) := by
    intro e
    rcases project e with ⟨p,inj,_⟩|⟨i,hit⟩
    · have := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
      omega
    apply no
    apply ProfileTrees.law.trans _ r
    cases i using Fin.cases with
    | zero => exact ProfileTrees.law.trans hit (tipIn _)
    | succ i => exact ProfileTrees.law.trans hit (child f i)
  exact ⟨node (SecondLift.extra f),
    ⟨⟨⟨ProfileTrees.law.trans a.1.1.1 sub,keep (by omega : d+1 < n+3) a.1.1.2⟩,by omega⟩,
      ⟨keep (by omega : d+1 < n+2) a.2.1.1,keep (by omega : d+1 < n+2) a.2.1.2⟩,
      sub,sz⟩,
    SecondLift.degreeDistinct (by omega : 1 < d+1) ((SecondLift.upExt A).2.trans sz.symm)⟩

#print axioms unaryArm
#print axioms branchArm
end TreeThree.AfterSpike
end
