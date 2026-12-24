import TreeThree.SideStepsLength

/-! The residual above the leaf has an edge for its least side.
Every surviving upper is a fork with E and one nonleaf side. -/
noncomputable section
namespace TreeThree.SingleSide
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
open SideSteps (One Many)
open RayShape (ray chain)
variable {b : Bool}

def Deep (k : Nat) (W : Tree 1) := One k W ∧ (edge k).n < W.n

theorem edgeBase (hk : 6 ≤ k) : One k (edge k) :=
  ⟨SideSteps.edgeBig hk,UpperSteps.separate k⟩

theorem domain (hk : 6 ≤ k) : Domain k (edge k) (One k) where
  base := edgeBase hk
  small := (sizes k).2.2.2.2.le
  good := fun w => ⟨w.1.1.1.1.1,(SideSteps.alternatives hk w.1).resolve_right w.2⟩
  close := by
    intro W U w h g
    have le := ProfileTrees.mono h
    have z := sizes k
    exact ⟨SideSteps.bigOf hk ((SideSteps.shallowDomain hk).close w.1.1.1
      (ProfileTrees.law.trans (edgeBase hk).1.1.1.1.2.2 h) g) (by omega),
      fun e => w.2 (ProfileTrees.law.trans e g)⟩

theorem mono (e : E T V) : E (fork (B k) T) (fork (B k) V) := by
  apply RayShape.align id Function.injective_id
  intro i
  rcases (by decide : ∀ j : Fin 2, j=0 ∨ j=1) i with rfl|rfl
  · exact ProfileTrees.law.refl _
  exact e

theorem view (hk : 6 ≤ k) (w : One k W) :
    ∃ T, E W (fork (B k) T) ∧ E (fork (B k) T) W ∧ W.n = k+4+T.n := by
  obtain ⟨n,f,l,r,p,q⟩ := SideSteps.front hk w.1.1.1
  have e : n < 2 := by
    by_contra! h
    apply w.2
    rw [←SideSteps.two]
    exact ProfileTrees.law.trans (SideSteps.enters p h) r
  rcases (by omega : n=0 ∨ n=1) with rfl|rfl
  · have h : E (node f) (up (B k)) := by
      rw [RayShape.degOne]
      exact RayShape.extend q
    have z := ProfileTrees.mono (ProfileTrees.law.trans l h)
    have := sizes k
    have := w.1.2
    omega
  have a : E W (fork (B k) (f 1)) := by
    refine ProfileTrees.law.trans l (RayShape.align id Function.injective_id ?_)
    intro i
    rcases (by decide : ∀ j : Fin 2, j=0 ∨ j=1) i with rfl|rfl
    · exact q
    exact ProfileTrees.law.refl _
  have c : E (fork (B k) (f 1)) W := by
    refine ProfileTrees.law.trans (RayShape.align id Function.injective_id ?_) r
    intro i
    rcases (by decide : ∀ j : Fin 2, j=0 ∨ j=1) i with rfl|rfl
    · exact p
    exact ProfileTrees.law.refl _
  refine ⟨_,a,c,?_⟩
  rw [le_antisymm (ProfileTrees.mono a) (ProfileTrees.mono c),forkSize,bSize]
  omega

#print axioms edgeBase
#print axioms domain
#print axioms mono
#print axioms view
end TreeThree.SingleSide
end
