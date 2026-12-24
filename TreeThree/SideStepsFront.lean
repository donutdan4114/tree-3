import TreeThree.UpperStepsFourth

/-! In every shallow upper a copy of the star E is a whole root
child. Orient one such child at index zero. -/
noncomputable section
namespace TreeThree.SideSteps
open TreeResearch GlobalExchange
open ProfileTrees (E)
open StarWarm (B J leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open TrioNext (Opt Live)
open MixOrder (Both)
open MarkedCut (top mid)
open LeastUpper (Fixed Game Above)
open MiddleSingle (Large Single line)
open MiddlePacket (R)
variable {k s r t n i j : Nat} {L C D W T V U T' V' : Tree 1} {x y z p q : Trio}
  {pre xs ys ws : List Trio}
variable {P : Tree 1 → Prop}
open GuardPair (fork forkSize)
open RayShape (node up upSize tip bush upIn tipIn bushSize tipSize project)
open LeastUpper (Cover Domain)
open MiddleCut (Strict start)
open StarWarm (more)
open UpperSteps (After Shallow branch edge double sizes term)
open FiveRows (side sideSize)

def NonemptySide (k : Nat) (W : Tree 1) := Shallow k W ∧ E (branch k) W
def Many (k : Nat) (W : Tree 1) := NonemptySide k W ∧ (branch k).n < W.n

theorem shallowBase (hk : 6 ≤ k) : Shallow k (up (B k)) :=
  ⟨UpperSteps.base hk,noSmall (by have := sizes k; omega)⟩

theorem shallowDomain (hk : 6 ≤ k) : Domain k (up (B k)) (Shallow k) where
  base := shallowBase hk
  small := (UpperSteps.domain hk).small
  good := fun w => (UpperSteps.domain hk).good w.1
  close := fun w u e => ⟨(UpperSteps.domain hk).close w.1 u e,
    fun h => w.2 (ProfileTrees.law.trans h e)⟩

theorem hasSide (hk : 6 ≤ k) (w : Shallow k W) :
    E (branch k) W ↔ (up (B k)).n < W.n := by
  have := sizes k
  refine ⟨fun h => by have := ProfileTrees.mono h; omega,fun l => ?_⟩
  by_contra n
  obtain ⟨V,v,_,b,_⟩ := UpperSteps.deep hk w.1 l n
  exact w.2 (ProfileTrees.law.trans (RayShape.extend v.2.2) b)

theorem branchBase (hk : 6 ≤ k) : NonemptySide k (branch k) :=
  ⟨UpperSteps.leafCase hk, ProfileTrees.law.refl _⟩

theorem branchDomain (hk : 6 ≤ k) : Domain k (branch k) (NonemptySide k) where
  base := branchBase hk
  small := by have := sizes k; omega
  good := fun w => ⟨w.1.1.1,w.2⟩
  close := fun w u e => ⟨(shallowDomain hk).close w.1
    (ProfileTrees.law.trans (branchBase hk).1.1.2.2 u) e,u⟩

theorem front (hk : 6 ≤ k) (w : Shallow k W) :
    ∃ n, ∃ f : Fin (n+1) → Tree 1, E W (node f) ∧ E (node f) W ∧
      E (B k) (f 0) ∧ E (f 0) (B k) := by
  obtain ⟨d,f,l,r,_⟩ := RayShape.split W
  obtain ⟨i,b⟩ := UpperSteps.childOver (ProfileTrees.law.trans w.1.2.2 l)
  have e := ProfileTrees.law.trans (RayShape.child _ i) r
  have le : (f i).n ≤ (B k).n := by
    by_contra! h
    have v := UpperSteps.afterOf hk ⟨b,fun m => w.1.1.2 (ProfileTrees.law.trans m e)⟩ h
      (fun m => w.1.2.1 (ProfileTrees.law.trans m e))
    apply w.2
    exact ProfileTrees.law.trans (RayShape.align (fun _ => i)
      (fun {_ _} _ => Subsingleton.elim _ _) (fun _ => v.2.2)) r
  have g := TrioNext.reverse b (le_antisymm (ProfileTrees.mono b) le)
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    let a := Equiv.swap (0 : Fin (n+1)) i
    refine ⟨n,f ∘ a,ProfileTrees.law.trans l (RayShape.align a.symm a.symm.injective ?_),
      ProfileTrees.law.trans (RayShape.align a a.injective (fun _ => ProfileTrees.law.refl _)) r,?_⟩
    · intro j
      rw [Function.comp_apply,Equiv.apply_symm_apply]
      exact ProfileTrees.law.refl _
    simp only [Function.comp_apply,a,Equiv.swap_apply_left]
    exact ⟨b,g⟩

#print axioms shallowBase
#print axioms shallowDomain
#print axioms hasSide
#print axioms branchBase
#print axioms branchDomain
#print axioms front
end TreeThree.SideSteps
end
