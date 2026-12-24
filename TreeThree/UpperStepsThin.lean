import TreeThree.UpperStepsChoice

/-! If the fork over E were played, the remaining upper trees
would be ordered by size. Extract both complete rows in that case. -/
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

def Thin (k : Nat) (W : Tree 1) := After k W ∧ ¬ E (fork (B k) tip) W

theorem thinBase (hk : 6 ≤ k) : Thin k (up (B k)) := by
  refine ⟨base hk,fun e => ?_⟩
  exact noSmall (by rw [forkSize]; omega : (B k).n < (fork (B k) tip).n) (GuardPair.dive e)

theorem Thin.more (hk : 6 ≤ k) (a : Thin k W) : Thin k (up W) :=
  ⟨above hk a.1,fun e => a.2 (GuardPair.dive e)⟩

theorem thinDomain (hk : 6 ≤ k) : Domain k (up (B k)) (Thin k) where
  base := thinBase hk
  small := (domain hk).small
  good := fun w => (domain hk).good w.1
  close := fun w u e => ⟨(domain hk).close w.1 u e,fun h => w.2 (ProfileTrees.law.trans h e)⟩

theorem Thin.step (hk : 6 ≤ k) (w : Thin k W) (l : (up (B k)).n < W.n) :
    ∃ V, Thin k V ∧ E W (up V) ∧ E (up V) W ∧ W.n = V.n+1 := by
  obtain ⟨V,v,a,b,z⟩ := deep hk w.1 l w.2
  exact ⟨V,⟨v,fun h => w.2 (ProfileTrees.law.trans h (ProfileTrees.law.trans (upIn V) b))⟩,a,b,z⟩

theorem thinOrder {W U : Tree 1} (hk : 6 ≤ k) (w : Thin k W) (u : Thin k U) (l : W.n ≤ U.n) : E W U := by
  by_cases small : W.n ≤ (up (B k)).n
  · have e := w.1.2.2
    exact ProfileTrees.law.trans (TrioNext.reverse e (le_antisymm (ProfileTrees.mono e) small)) u.1.2.2
  obtain ⟨T,t,h,_,lt⟩ := w.step hk (by omega)
  obtain ⟨V,v,_,b,lv⟩ := u.step hk (by omega)
  have sub := thinOrder hk t v (by omega)
  exact ProfileTrees.law.trans h (ProfileTrees.law.trans (RayShape.extend sub) b)
termination_by W.n
decreasing_by omega

theorem thinOpt (eq : k = leaves-1)
    (opt : Opt (Trio.initial+4) (Game k (Thin k)) xs) :
    ∃ x ts vs, xs = (x::ts)++vs ∧ Opt (Trio.initial+5) (Fixed k (up (up (B k)))) ts ∧
      Opt (Trio.initial+5+ts.length) (Fixed k (up (B k))) vs := by
  have hk : 6 ≤ k := by subst k; decide
  have w := (thinBase hk).more hk
  have a : Cover (up (B k)) (Thin k) (up (up (B k))) := ⟨w,by rw [upSize]; omega⟩
  have b : Cover (up (up (B k))) (Thin k) (up (up (up (B k)))) := ⟨w.more hk,by rw [upSize]; omega⟩
  have d : OneCover.Dominates (up (up (B k))) (OneCover.AboveBase (up (B k)) (Thin k)) :=
    OneCover.chain (fun {_ _} u v => thinOrder hk u.1 v.1)
  obtain ⟨x,ts,vs,_,rfl,_,_,h,g,_,_⟩ := OneCover.twoRows eq (thinDomain hk)
    (OneCover.chain (thinOrder hk)) a b d (by
      have : Trio.initial = 3*k+8 := by subst k; decide
      rw [upSize,bSize]; omega) opt
  exact ⟨_,_,_,rfl,h,g⟩

#print axioms thinBase
#print axioms Thin.more
#print axioms thinDomain
#print axioms Thin.step
#print axioms thinOrder
#print axioms thinOpt
end TreeThree.UpperSteps
end
