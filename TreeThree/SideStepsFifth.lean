import TreeThree.SideStepsFirst

/-! Three complete pair rows and the single-side residual. -/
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

theorem nonemptyEq (hk : 6 ≤ k) :
    OneCover.AboveBase (up (B k)) (Shallow k) = NonemptySide k := by
  funext W
  apply propext
  exact and_congr_right fun a => (hasSide hk a).symm

theorem peel (eq : k = leaves-1) (opt : Opt (Trio.initial+4) (Game k (Shallow k)) xs) :
    ∃ x rest leaf unary, xs = ((x::rest)++leaf)++unary ∧ Both x (term k (side k)) ∧
      Opt (Trio.initial+5) (Game k (One k)) rest ∧
      Opt (Trio.initial+5+rest.length) (Fixed k (branch k)) leaf ∧
      Opt (Trio.initial+5+rest.length+leaf.length) (Fixed k (up (B k))) unary := by
  have hk : 6 ≤ k := by subst k; decide
  have tt : Trio.initial = 3*k+8 := by subst k; decide
  have z := sizes k
  obtain ⟨pre,unary,rfl,h,u,_⟩ := LeastUpper.split eq (shallowDomain hk)
    (.inl ⟨by omega,_,(branchBase hk).1,by omega⟩) opt
  rw [OneCover.first (shallowDomain hk),nonemptyEq hk] at h
  rw [LeastUpper.lastEq (shallowDomain hk)] at u
  obtain ⟨pre,leaf,rfl,a,b,_⟩ := LeastUpper.split eq (branchDomain hk)
    (.inr ⟨by omega,_,_,⟨(sideBig hk).1,by omega⟩,⟨(edgeBig hk).1,by omega⟩,
      UpperSteps.separate k⟩) h
  rw [OneCover.first (branchDomain hk)] at a
  rw [LeastUpper.lastEq (branchDomain hk)] at b
  obtain ⟨x,rest,rfl,f,g⟩ := first eq a
  rw [List.length_cons,show Trio.initial+4+(rest.length+1) = Trio.initial+5+rest.length by omega] at b
  rw [List.length_append,List.length_cons,show Trio.initial+4+(rest.length+1+leaf.length) =
    Trio.initial+5+rest.length+leaf.length by omega] at u
  exact ⟨_,_,_,_,rfl,f,g,b,u⟩

theorem stages (eq : k = leaves-1)
    (opt : Opt Trio.initial TrioMore.Three (x::y::xs)) :
    ∃ z w v rest leaf unary pairs tail,
      xs = (z::w::(((v::rest)++leaf)++unary))++pairs++tail ∧
      Both z (MiddleCut.start k) ∧ Both w (term k (double k)) ∧ Both v (term k (side k)) ∧
      Opt (Trio.initial+5) (Game k (One k)) rest ∧
      Opt (Trio.initial+5+rest.length) (Fixed k (branch k)) leaf ∧
      Opt (Trio.initial+5+rest.length+leaf.length) (Fixed k (up (B k))) unary ∧
      Opt (Trio.initial+5+rest.length+leaf.length+unary.length) (MiddleCut.Pairs k) pairs ∧
      Opt (Trio.initial+5+rest.length+leaf.length+unary.length+pairs.length) (MarkedCut.Later k) tail := by
  obtain ⟨z,w,rs,pairs,tail,rfl,m,n,h,a,b⟩ := UpperSteps.stages eq opt
  obtain ⟨v,rest,leaf,unary,rfl,e,f,g,j⟩ := peel eq h
  rw [List.length_append,List.length_append,List.length_cons,
    show Trio.initial+4+(rest.length+1+leaf.length+unary.length) =
      Trio.initial+5+rest.length+leaf.length+unary.length by omega] at a b
  exact ⟨_,_,_,_,_,_,_,_,rfl,m,n,e,f,g,j,a,b⟩

theorem fifth (eq : k = leaves-1)
    (opt : Opt Trio.initial TrioMore.Three (x::y::z::p::q::xs)) :
    Both q ![side k,J k,J k] := by
  obtain ⟨_,_,_,_,_,_,_,_,e,_,_,g,_⟩ := stages eq opt
  simp only [List.cons_append,List.cons.injEq] at e
  exact e.2.2.1.symm ▸ g

#print axioms nonemptyEq
#print axioms peel
#print axioms stages
#print axioms fifth
end TreeThree.SideSteps
end
