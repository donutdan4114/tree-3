import TreeThree.SingleSideAttain

/-! The two compatible side choices in every unrestricted optimum. -/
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

theorem sixthSeventh (eq : k = leaves-1) {d e f g h : Trio}
    (opt : Opt Trio.initial TrioMore.Three (x::y::d::e::f::g::h::xs)) :
    ∃ b, Both g (term k (label k (!b) 3)) ∧ Both h (term k (label k b 4)) := by
  obtain ⟨z,w,v,rest,leaf,unary,pairs,tail,l,_,_,_,q,_⟩ := SideSteps.stages eq opt
  obtain ⟨b,a,c,front,back,rfl,u,j,_⟩ := split eq q
  simp only [List.cons_append,List.cons.injEq] at l
  obtain ⟨_,_,_,rfl,rfl,_⟩ := l
  exact ⟨b,u,j⟩

theorem rows (eq : k = leaves-1) (opt : Opt Trio.initial TrioMore.Three (x::y::xs)) :
    ∃ b d e f g h a c leaf unary pairs tail,
      xs = d::e::f::g::h::(a++c++leaf++unary++pairs++tail) ∧
      Both d (MiddleCut.start k) ∧ Both e (term k (double k)) ∧ Both f (term k (side k)) ∧
      Both g (term k (label k (!b) 3)) ∧ Both h (term k (label k b 4)) ∧
      Opt (Trio.initial+7) (Fixed k (label k b 3)) a ∧
      Opt (Trio.initial+7+a.length) (Fixed k (edge k)) c ∧
      Opt (Trio.initial+7+a.length+c.length) (Fixed k (branch k)) leaf ∧
      Opt (Trio.initial+7+a.length+c.length+leaf.length) (Fixed k (up (B k))) unary ∧
      Opt (Trio.initial+7+a.length+c.length+leaf.length+unary.length) (MiddleCut.Pairs k) pairs ∧
      Opt (Trio.initial+7+a.length+c.length+leaf.length+unary.length+pairs.length)
        (MarkedCut.Later k) tail := by
  obtain ⟨d,e,f,rest,leaf,unary,pairs,tail,rfl,l,h,u,m,p,q,r,t⟩ := SideSteps.stages eq opt
  obtain ⟨b,g,j,a,c,rfl,v,w,n,o,_⟩ := split eq m
  have price : Trio.initial+5+((g::j::a)++c).length = Trio.initial+7+a.length+c.length := by
    rw [List.length_append,List.length_cons,List.length_cons]; omega
  rw [price] at p q r t
  exact ⟨b,d,e,f,g,j,a,c,leaf,unary,pairs,tail,by simp only [List.cons_append,List.append_assoc],
    l,h,u,v,w,n,o,p,q,r,t⟩

#print axioms sixthSeventh
#print axioms rows
end TreeThree.SingleSide
end
