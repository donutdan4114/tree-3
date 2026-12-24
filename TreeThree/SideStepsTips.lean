import TreeThree.SideStepsFront

/-! If the edge is excluded, the side forest consists only of tips.
Otherwise the comparison uses the first nonleaf side. -/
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

def tips (k n : Nat) : Tree 1 := node (Fin.cons (B k) (fun _ : Fin n => tip))

theorem tipCost (k n) : (tips k n).n = k+4+n := by
  simp [tips,RayShape.total,Fin.sum_univ_succ,bSize]
  omega

theorem one (k) : tips k 1 = branch k := by
  unfold tips branch fork
  congr 1
  funext i
  rcases (by decide : ∀ j : Fin 2, j=0 ∨ j=1) i with rfl|rfl <;> rfl

theorem two (k) : tips k 2 = side k := by
  unfold tips side
  congr 1
  funext i
  rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) i with rfl|rfl|rfl <;> rfl

theorem enters {m n : Nat} {f : Fin (n+1) → Tree 1} (h : E (B k) (f 0)) (l : m ≤ n) :
    E (tips k m) (node f) := by
  have a : m+1 ≤ n+1 := by omega
  apply RayShape.align (Fin.castLE a) (Fin.castLE_injective a)
  intro i
  cases i using Fin.cases with
  | zero => exact h
  | succ _ => exact tipIn _

theorem tipsOrder {m n : Nat} (l : m ≤ n) : E (tips k m) (tips k n) :=
  enters (ProfileTrees.law.refl _) l

theorem allTips (hk : 6 ≤ k) (a : Shallow k W) (m : ¬ E (edge k) W) :
    ∃ n, E W (tips k n) ∧ E (tips k n) W ∧ W.n = k+4+n := by
  obtain ⟨n,f,l,r,p,q⟩ := front hk a
  have v := ProfileTrees.law.trans (enters p (le_refl n)) r
  have u : E W (tips k n) := by
    refine ProfileTrees.law.trans l (RayShape.align id Function.injective_id ?_)
    intro i
    cases i using Fin.cases with
    | zero => exact q
    | succ j =>
      have sz : (f j.succ).n = 1 := by
        have := (f j.succ).nonempty
        by_contra d
        have g : E (up tip) (f j.succ) := RayShape.edge (by omega)
        apply m
        apply ProfileTrees.law.trans _ r
        apply RayShape.align (f:=![B k,up tip]) ![0,j.succ]
        · intro x y eq
          rcases (by decide : ∀ z : Fin 2, z=0 ∨ z=1) x with rfl|rfl <;> rcases (by decide : ∀ z : Fin 2, z=0 ∨ z=1) y with rfl|rfl
          · rfl
          · exact (Fin.succ_ne_zero j eq.symm).elim
          · exact (Fin.succ_ne_zero j eq).elim
          rfl
        intro x
        rcases (by decide : ∀ z : Fin 2, z=0 ∨ z=1) x with rfl|rfl
        · exact p
        exact g
      exact RayShape.one sz
  exact ⟨_,u,v,(le_antisymm (ProfileTrees.mono u) (ProfileTrees.mono v)).trans (tipCost k n)⟩

theorem alternatives (hk : 6 ≤ k) (a : Many k W) :
    E (edge k) W ∨ E (side k) W := by
  by_cases e : E (edge k) W
  · exact .inl e
  obtain ⟨n,_,h,z⟩ := allTips hk a.1.1 e
  right
  rw [←two]
  have := sizes k
  exact ProfileTrees.law.trans (tipsOrder (by have := a.2; omega : 2 ≤ n)) h

#print axioms tipCost
#print axioms one
#print axioms two
#print axioms enters
#print axioms tipsOrder
#print axioms allTips
#print axioms alternatives
end TreeThree.SideSteps
end
