import TreeThree.SingleSideStart

/-! The only two side choices needed for the length calculation.
The common next pair budget does not depend on the ray type. -/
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

theorem split (eq : k = leaves-1) (opt : Opt (Trio.initial+5) (Game k (One k)) xs) :
    ∃ b x y front back, xs = (x::y::front)++back ∧
      Both x (term k (label k (!b) 3)) ∧ Both y (term k (label k b 4)) ∧
      Opt (Trio.initial+7) (Fixed k (label k b 3)) front ∧
      Opt (Trio.initial+7+front.length) (Fixed k (edge k)) back ∧
      Trio.Maximum (MiddleCut.Pairs k) (3*(k+3)+2) front.length ∧
      Trio.Maximum (MiddleCut.Pairs k) (3*(k+3)+(3+front.length)) back.length := by
  have hk : 6 ≤ k := by subst k; decide
  have tt : Trio.initial = 3*k+8 := by subst k; decide
  have z := sizes k
  obtain ⟨pre,back,rfl,h,v,_⟩ := LeastUpper.split eq (domain hk)
    (.inr ⟨by omega,_,_,covered hk true,covered hk false,distinct k false 3⟩) opt
  rw [OneCover.first (domain hk)] at h
  rw [LeastUpper.lastEq (domain hk)] at v
  obtain ⟨b,x,tail,rfl,u,a⟩ := start eq h
  have p := price k b 3 (by decide)
  obtain ⟨y,front,W,rfl,w,g,m,n⟩ := OneCover.row eq (classOf hk b)
    (OneCover.chain (order hk)) (by omega) (OneCover.enough eq (by omega)) a
  obtain ⟨i,_,l,f,r⟩ := form hk w.1
  have e : i = 4 := by have := w.2; omega
  subst i
  rw [List.length_cons,List.length_cons,show Trio.initial+5+(front.length+1+1) =
    Trio.initial+7+front.length by omega] at v
  exact ⟨b,_,_,_,_,rfl,u,⟨TrioNext.law.trans g.1 (MixOrder.vec f (ProfileTrees.law.refl _)
    (ProfileTrees.law.refl _)),TrioNext.law.trans (MixOrder.vec r (ProfileTrees.law.refl _)
    (ProfileTrees.law.refl _)) g.2⟩,m,v,n,SideSteps.pairRow hk (domain hk).top v (by omega)⟩

theorem length (eq : k = leaves-1) (m : Trio.Maximum (Game k (One k)) (Trio.initial+5) n) :
    ∃ a b, n = 2+a+b ∧ Trio.Maximum (MiddleCut.Pairs k) (3*(k+3)+2) a ∧
      Trio.Maximum (MiddleCut.Pairs k) (3*(k+3)+(3+a)) b := by
  obtain ⟨xs,p,h,rfl⟩ := m.1
  obtain ⟨_,_,_,front,back,rfl,_,_,_,_,l,r⟩ := split eq (TrioNext.ofMaximum m p h rfl)
  exact ⟨_,_,by rw [List.length_append,List.length_cons,List.length_cons]; omega,l,r⟩

#print axioms split
#print axioms length
end TreeThree.SingleSide
end
