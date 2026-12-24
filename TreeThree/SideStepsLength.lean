import TreeThree.SideStepsFifth

/-! Three independent rows at successive budgets. In the displayed
pair budgets the fixed upper E still contributes its b vertices. -/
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

theorem pairRow (hk : 6 ≤ k) (u : top k U) (opt : Opt s (Fixed k U) xs)
    (fee : s+(k+3) = (3*(k+3)+r)+U.n) :
    Trio.Maximum (MiddleCut.Pairs k) (3*(k+3)+r) xs.length := by
  rw [LeastUpper.pairsEq hk]
  exact LeastUpper.fixedMaximum u (MiddleCut.bTop hk)
    ⟨⟨_,opt.1,opt.2.1,rfl⟩,opt.2.2⟩ (by rw [bSize]; exact fee)

theorem length (eq : k = leaves-1) :
    ∃ q a b c n, Trio.Maximum (Game k (One k)) (Trio.initial+5) q ∧
      Trio.Maximum (MiddleCut.Pairs k) (3*(k+3)+(2+q)) a ∧
      Trio.Maximum (MiddleCut.Pairs k) (3*(k+3)+(3+q+a)) b ∧
      Trio.Maximum (MiddleCut.Pairs k) (3*(k+3)+(4+q+a+b)) c ∧
      Trio.Maximum (MarkedCut.Later k) (Trio.initial+5+q+a+b+c) n ∧
      TrioMore.triple Trio.initial = 5+q+a+b+c+n := by
  have hk : 6 ≤ k := by subst k; decide
  have tt : Trio.initial = 3*k+8 := by subst k; decide
  obtain ⟨xs,play,all,len⟩ := (TrioMore.tripleSpec Trio.initial).1
  have opt := TrioNext.ofMaximum (TrioMore.tripleSpec _) play all len
  have long := BinaryDelay.length (by decide : 42 ≤ Trio.initial) opt
  have bound := BinaryDelay.reach (by decide : 42 ≤ Trio.initial)
  match xs with
  | [] => rw [List.length_nil] at long; omega
  | [_] => rw [List.length_cons,List.length_nil] at long; omega
  | x::y::zs =>
    obtain ⟨z,w,v,rest,leaf,unary,pairs,tail,e,_,_,_,h,f,g,r,a⟩ := stages eq opt
    have sz := sizes k
    refine ⟨rest.length,leaf.length,unary.length,pairs.length,tail.length,
      ⟨⟨_,h.1,h.2.1,rfl⟩,h.2.2⟩,pairRow hk (branchDomain hk).top f (by omega),
      pairRow hk (shallowDomain hk).top g (by omega),?_,⟨⟨_,a.1,a.2.1,rfl⟩,a.2.2⟩,?_⟩
    · rw [show 3*(k+3)+(4+rest.length+leaf.length+unary.length) =
        Trio.initial+5+rest.length+leaf.length+unary.length by omega]
      exact ⟨⟨_,r.1,r.2.1,rfl⟩,r.2.2⟩
    rw [e] at len
    simp only [List.length_cons,List.length_append] at len
    omega

#print axioms pairRow
#print axioms length
end TreeThree.SideSteps
end
