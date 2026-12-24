import TreeThree.SideStepsTips

/-! Upper shapes with a small side forest. -/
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

theorem smallSide {n : Nat} {f : Fin n → Tree 1} (hk : 6 ≤ k) (a : n ≤ 4)
    {i : Fin n} (h : f i = B k) (small : ∀ j, f j = B k ∨ (f j).n ≤ 3) :
    Shallow k (node f) := by
  have sub : E (up (B k)) (node f) := RayShape.align (fun _ => i)
    (fun {_ _} _ => Subsingleton.elim _ _) (fun _ => h.symm ▸ ProfileTrees.law.refl _)
  have miss {W : Tree 1} (z : 3 < W.n) (m : ¬ E W (B k)) (j : Fin n) :
      ¬ E W (f j) := by
    rcases small j with e|l
    · rw [e]
      exact m
    exact noSmall (by omega)
  have no {d : Nat} {g : Fin d → Tree 1} (b : 4 < d) (z : 3 < (node g).n)
      (m : ¬ E (node g) (B k)) : ¬ E (node g) (node f) := by
    intro e
    rcases project e with ⟨p,inj,_⟩|⟨j,u⟩
    · have := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
      omega
    exact miss z m j u
  refine ⟨⟨⟨ProfileTrees.law.trans (upIn _) sub,
    no (by omega : 4 < k+1) (by change 3 < (J k).n; rw [jSize]; omega) (MiddleCut.bTop hk).2⟩,
    no (by omega : 4 < k+3) (by change 3 < (bush (k+3)).n; rw [bushSize]; omega)
    (noSmall (by change (bush (k+3)).n > (B k).n; rw [bushSize,bSize]; omega)),sub⟩,?_⟩
  intro e
  obtain ⟨j,g⟩ := UpperSteps.childOver e
  exact miss (by rw [upSize,bSize]; omega : 3 < (up (B k)).n)
    (noSmall (by rw [upSize]; omega)) j g

theorem bigOf (hk : 6 ≤ k) (w : Shallow k W) (z : (branch k).n < W.n) : Many k W :=
  ⟨⟨w,(hasSide hk w).mpr (by have := sizes k; omega)⟩,z⟩

theorem sideBig (hk : 6 ≤ k) : Many k (side k) :=
  bigOf hk (UpperSteps.sideCase hk) (by have := sizes k; omega)

theorem edgeBig (hk : 6 ≤ k) : Many k (edge k) :=
  bigOf hk (UpperSteps.edgeCase hk) (by have := sizes k; omega)

theorem forkBig (hk : 6 ≤ k) (a : T.n = 3) : Many k (fork (B k) T) := by
  apply bigOf hk
  · apply smallSide hk (by decide : 2 ≤ 4) (i:=0) rfl
    intro i
    rcases (by decide : ∀ j : Fin 2, j=0 ∨ j=1) i with rfl|rfl
    · exact .inl rfl
    exact .inr a.le
  have := UpperSteps.sizes k
  rw [forkSize,bSize,a]
  omega

theorem tripleBig (hk : 6 ≤ k) : Many k (tips k 3) := by
  apply bigOf hk
  · apply smallSide hk (by decide : 3+1 ≤ 4) (i:=0) rfl
    intro i
    cases i using Fin.cases with
    | zero => exact .inl rfl
    | succ _ => exact .inr (by change tip.n ≤ 3; rw [tipSize]; decide)
  rw [tipCost]
  have := sizes k
  omega

#print axioms smallSide
#print axioms bigOf
#print axioms sideBig
#print axioms edgeBig
#print axioms forkBig
#print axioms tripleBig
end TreeThree.SideSteps
end
