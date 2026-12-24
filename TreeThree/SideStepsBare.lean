import TreeThree.SideStepsSmall

/-! The moves surviving a single edge in the side forest all have
only leaf children beside E. One cover now suffices. -/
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

def Bare (k : Nat) (W : Tree 1) := Many k W ∧ ¬ E (edge k) W

theorem bareTwo (hk : 6 ≤ k) : Bare k (side k) := by
  refine ⟨sideBig hk,fun e => ?_⟩
  have := sizes k
  exact UpperSteps.separate k (TrioNext.reverse e (by omega))

theorem bareThree (hk : 6 ≤ k) : Bare k (tips k 3) := by
  refine ⟨tripleBig hk,?_⟩
  have n : ¬ E (up tip) tip := noSmall (by rw [upSize]; omega)
  let f : Fin 4 → Tree 1 := Fin.cons (B k) (fun _ : Fin 3 => tip)
  have z (j : Fin 4) : f j = B k ∨ f j = tip := by
    cases j using Fin.cases with
    | zero => exact .inl rfl
    | succ _ => exact .inr rfl
  intro e
  change E (node ![B k,up tip]) (node f) at e
  rcases project e with ⟨p,inj,h⟩|⟨i,m⟩
  · have only (i : Fin 2) (a : E (up tip) (f (p i))) : p i = 0 := by
      by_contra ne
      have r : f (p i) = tip := by
        generalize p i = j at *
        cases j using Fin.cases with
        | zero => exact (ne rfl).elim
        | succ _ => rfl
      exact n (r ▸ a)
    have le : E (up tip) (B k) := RayShape.edge (by rw [bSize]; omega)
    exact (by decide : (0 : Fin 2) ≠ 1)
      (inj ((only 0 (ProfileTrees.law.trans le (h 0))).trans (only 1 (h 1)).symm))
  have l := ProfileTrees.mono m
  change (edge k).n ≤ _ at l
  have := sizes k
  rcases z i with a|a
  · rw [a,bSize] at l; omega
  rw [a,tipSize] at l; omega

theorem bareOrder (hk : 6 ≤ k) (w : Bare k W) (v : Bare k V) (l : W.n ≤ V.n) :
    E W V := by
  obtain ⟨n,u,_,a⟩ := allTips hk w.1.1.1 w.2
  obtain ⟨m,_,g,b⟩ := allTips hk v.1.1.1 v.2
  exact ProfileTrees.law.trans u (ProfileTrees.law.trans (tipsOrder (by omega : n ≤ m)) g)

theorem bareClass (hk : 6 ≤ k) : OneCover.Class k (side k) (Bare k) where
  base := bareTwo hk
  some := ⟨_,bareThree hk,by rw [tipCost,sideSize]⟩
  good := by
    intro W w
    have l := w.1.2
    have := sizes k
    exact ⟨w.1.1.1.1.1,bareOrder hk (bareTwo hk) w (by omega)⟩

theorem bareRow (eq : k = leaves-1)
    (opt : Opt (Trio.initial+5) (Game k (Bare k)) xs) :
    ∃ x tail, xs = x::tail ∧ Opt (Trio.initial+6) (Fixed k (side k)) tail := by
  have hk : 6 ≤ k := by subst k; decide
  have tt : Trio.initial = 3*k+8 := by subst k; decide
  obtain ⟨x,tail,_,rfl,_,_,h,_⟩ := OneCover.row eq (bareClass hk)
    (OneCover.chain (bareOrder hk)) (by rw [sideSize]; omega)
    (OneCover.enough eq (by omega)) opt
  exact ⟨_,_,rfl,h⟩

#print axioms bareTwo
#print axioms bareThree
#print axioms bareOrder
#print axioms bareClass
#print axioms bareRow
end TreeThree.SideSteps
end
