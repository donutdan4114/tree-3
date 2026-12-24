import TreeThree.SingleSideBase

/-! The fork and path of size three are the only small sides.
After either one, surviving sides compare by size. -/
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

def label (k : Nat) (b : Bool) (i : Nat) := fork (B k) (ray b i)

def Tail (k : Nat) (b : Bool) (W : Tree 1) := Deep k W ∧ ¬ E (label k (!b) 3) W

theorem price (k b i) (h : 1 ≤ i) : (label k b i).n = k+4+i := by
  rw [label,forkSize,bSize,RayShape.size b h]
  omega

theorem either (hk : 6 ≤ k) (w : Deep k W) : ∃ b, E (label k b 3) W := by
  obtain ⟨T,_,r,z⟩ := view hk w.1
  have l := w.2
  have h := sizes k
  have sz : 3 ≤ T.n := by omega
  by_cases m : E (chain 2) T
  · exact ⟨true,ProfileTrees.law.trans (mono m) r⟩
  have a := RayShape.starOf m
  have v := TrioNext.reverse a (by rw [bushSize]; omega)
  exact ⟨false,ProfileTrees.law.trans (mono (ProfileTrees.law.trans
    (more (by omega : 2 ≤ T.n-1)) v)) r⟩

theorem rayOf (m : ¬ E (ray (!b) 3) T) : E T (ray b T.n) := by
  cases b
  · exact RayShape.starOf m
  exact RayShape.pathOf m

theorem form (hk : 6 ≤ k) (w : Tail k b W) :
    ∃ i, 3 ≤ i ∧ W.n = k+4+i ∧ E W (label k b i) ∧ E (label k b i) W := by
  obtain ⟨T,l,r,z⟩ := view hk w.1.1
  have h := w.1.2
  have sz := sizes k
  have e : E T (ray b T.n) := rayOf (fun m => w.2 (ProfileTrees.law.trans (mono m) r))
  have a := ProfileTrees.law.trans l (mono (k:=k) e)
  exact ⟨T.n,by omega,z,a,TrioNext.reverse a (by rw [price k b T.n (by omega)]; exact z)⟩

theorem order (hk : 6 ≤ k) (w : Tail k b W) (u : Tail k b U) (l : W.n ≤ U.n) :
    E W U := by
  obtain ⟨i,a,f,p,_⟩ := form hk w
  obtain ⟨j,_,g,_,q⟩ := form hk u
  exact ProfileTrees.law.trans p (ProfileTrees.law.trans
    (mono (RayShape.mono b (by omega : 1 ≤ i) (by omega : i ≤ j))) q)

theorem distinct (k) (b : Bool) (i : Nat) : ¬ E (label k (!b) 3) (label k b i) := by
  intro h
  have e := RayShape.kindEq (by decide : 3 ≤ 3) (GuardPair.cancel h)
  cases b <;> contradiction

#print axioms price
#print axioms either
#print axioms rayOf
#print axioms form
#print axioms order
#print axioms distinct
end TreeThree.SingleSide
end
