import TreeThree.SingleSideTie
import TreeThree.FivePairProduct

/-! Transfer both choices back into optimal unrestricted triples.
Only the single-side subgame is replaced. -/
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

theorem productOf (hk : 6 ≤ k) (h : Game k (One k) x) : MarkedCut.Product k x := by
  obtain ⟨W,T,V,g,w,t,v⟩ := h
  exact ⟨_,_,_,g,((domain hk).good w).1,t,v⟩

theorem prior {a b c d e : Trio} (hk : 6 ≤ k) (i : Both a (MarkedCut.first k))
    (j : Both b ![J k,J k,J k]) (l : Both c (MiddleCut.start k))
    (h : Both d (term k (double k))) (u : Both e (term k (side k)))
    (m : Game k (One k) x) (y) (mem : y ∈ [a,b,c,d,e]) : ¬ Match y x := by
  have early := productOf hk m
  rw [←MarkedCut.product hk j] at early
  obtain ⟨W,T,V,g,w,t,v⟩ := m
  have shallow := w.1.1.1
  have miss {L : Tree 1} (above : E (B k) L) (no : ¬ E L W)
      {z : Trio} (s : Both z (term k L)) (f : Match z x) : False := by
    obtain ⟨p,_,r⟩ := TrioNext.law.trans s.2 (TrioNext.law.trans f g.1)
    have r' := r 0
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) (p 0) with z|z|z <;> rw [z] at r'
    · exact no r'
    · exact t.2 (ProfileTrees.law.trans above r')
    exact v.2 (ProfileTrees.law.trans above r')
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact fun hit => early.1.1.2 (TrioNext.law.trans i.2 hit)
  · exact early.2 _ (.head _)
  · exact miss (more (by omega : k+2 ≤ k+3)) shallow.1.2.1 l
  · exact miss (ProfileTrees.law.trans (upIn _) (upIn _)) shallow.2 h
  exact miss (UpperSteps.sideCase hk).1.1.1 w.2 u

theorem future (hk : 6 ≤ k) (h : Game k (One k) x)
    (m : Fixed k (branch k) y ∨ Fixed k (up (B k)) y ∨
      MiddleCut.Pairs k y ∨ MarkedCut.Later k y) : ¬ Match x y := by
  have a := productOf hk h
  obtain ⟨W,T,V,g,w,t,v⟩ := h
  have le := w.1.2
  have sz := sizes k
  have f : Fixed k W x := ⟨_,_,g,t,v⟩
  have u := ((domain hk).good w).1
  rcases m with p|p|p|p
  · exact UpperSteps.avoid u f p (noSmall le)
  · exact UpperSteps.avoid u f p (noSmall (by omega))
  · rw [LeastUpper.pairsEq hk] at p
    exact UpperSteps.avoid u f p (noSmall (by rw [bSize]; omega))
  exact fun e => p.2 (a.marked.map e)

#print axioms productOf
#print axioms prior
#print axioms future
end TreeThree.SingleSide
end
