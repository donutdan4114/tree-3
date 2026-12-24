import TreeThree.UpperStepsThin

/-! The short alternatives used to defeat the unary residual. -/
noncomputable section
namespace TreeThree.UpperSteps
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

open FiveRows (side sideSize)
def branch (k : Nat) := fork (B k) tip
def edge (k : Nat) := fork (B k) (up tip)
def double (k : Nat) := up (up (B k))

theorem low (hk : 6 ≤ k) {n : Nat} {f : Fin n → Tree 1} (small : n ≤ 3)
    {i : Fin n} (h : f i = B k) (all : ∀ j, E (f j) (B k)) :
    After k (node f) ∧ ¬ E (double k) (node f) := by
  have sub : E (up (B k)) (node f) := RayShape.align (fun _ => i)
    (fun {_ _} _ => Subsingleton.elim _ _) (fun _ => h.symm ▸ ProfileTrees.law.refl _)
  have dive {d : Nat} {g : Fin d → Tree 1} (a : 3 < d) (e : E (node g) (node f)) :
      E (node g) (B k) := by
    rcases project e with ⟨p,inj,_⟩|⟨j,u⟩
    · have := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
      omega
    exact ProfileTrees.law.trans u (all j)
  refine ⟨⟨⟨ProfileTrees.law.trans (upIn _) sub,
    fun e => (MiddleCut.bTop hk).2 (dive (by omega : 3 < k+1) e)⟩,
    fun e => noSmall (by rw [bushSize,bSize]; omega : (B k).n < (bush (k+3)).n)
      (dive (by omega : 3 < k+3) e),sub⟩,?_⟩
  intro e
  obtain ⟨j,g⟩ := childOver e
  exact noSmall (by rw [upSize]; omega : (B k).n < (up (B k)).n)
    (ProfileTrees.law.trans g (all j))

theorem lowFork (hk : 6 ≤ k) (h : E T (B k)) :
    After k (fork (B k) T) ∧ ¬ E (double k) (fork (B k) T) := by
  apply low hk (by decide : 2 ≤ 3) (i:=0) rfl
  intro j
  rcases (by decide : ∀ i : Fin 2, i=0 ∨ i=1) j with rfl|rfl
  · exact ProfileTrees.law.refl _
  exact h

theorem leafCase (hk : 6 ≤ k) :
    After k (branch k) ∧ ¬ E (double k) (branch k) := lowFork hk (tipIn _)

theorem edgeCase (hk : 6 ≤ k) :
    After k (edge k) ∧ ¬ E (double k) (edge k) := by
  apply lowFork hk
  exact RayShape.edge (by rw [bSize]; omega)

theorem sideCase (hk : 6 ≤ k) :
    After k (side k) ∧ ¬ E (double k) (side k) := by
  apply low hk (by decide : 3 ≤ 3) (i:=0) rfl
  intro i
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact ProfileTrees.law.refl _
  · exact tipIn _
  exact tipIn _

theorem sizes (k) : (up (B k)).n = k+4 ∧ (double k).n = k+5 ∧
    (branch k).n = k+5 ∧ (side k).n = k+6 ∧ (edge k).n = k+6 := by
  simp only [double,branch,edge,forkSize,sideSize,upSize,tipSize,bSize]
  refine ⟨?_,?_,?_,trivial,?_⟩ <;> omega

theorem separate (k) : ¬ E (side k) (edge k) := by
  have h := sizes k
  intro e
  exact SecondLift.degreeDistinct (by decide : 2 < 3)
    (f:=![B k,up tip]) (g:=![B k,tip,tip])
    (by change (edge k).n = (side k).n; omega)
    (TrioNext.reverse e (by change (side k).n = (edge k).n; omega))

#print axioms low
#print axioms lowFork
#print axioms leafCase
#print axioms edgeCase
#print axioms sideCase
#print axioms sizes
#print axioms separate
end TreeThree.UpperSteps
end
