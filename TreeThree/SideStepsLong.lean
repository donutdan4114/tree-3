import TreeThree.SideStepsBare

/-! Exchange a one-edge side and three tips for two tips, one
fork and one path, preserving the pair row exactly. -/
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

open RayShape (chain chainSize)
def splitTree (k) := fork (B k) (bush 2)
def pathTree (k) := fork (B k) (chain 2)

theorem noFork (hk : 6 ≤ k) (t : T.n = 3) : ¬ E (side k) (fork (B k) T) := by
  intro e
  rcases project e with ⟨p,inj,_⟩|⟨i,a⟩
  · have := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
    omega
  have l := ProfileTrees.mono a
  change (side k).n ≤ (![B k,T] i).n at l
  rcases (by decide : ∀ i : Fin 2, i=0 ∨ i=1) i with rfl|rfl
  · change (side k).n ≤ (B k).n at l
    rw [sideSize,bSize] at l; omega
  change (side k).n ≤ T.n at l
  rw [sideSize] at l; omega

theorem extra (hk : 6 ≤ k) : Many k (splitTree k) ∧ Many k (pathTree k) ∧
    (splitTree k).n = k+7 ∧ (pathTree k).n = k+7 ∧ ¬ E (side k) (splitTree k) ∧
    ¬ E (side k) (pathTree k) ∧ ¬ E (splitTree k) (pathTree k) := by
  have s : (bush 2).n = 3 := by rw [bushSize]
  have p : (chain 2).n = 3 := chainSize _
  refine ⟨forkBig hk s,forkBig hk p,?_,?_,noFork hk s,noFork hk p,?_⟩
  · rw [splitTree,forkSize,s,bSize]; omega
  · rw [pathTree,forkSize,p,bSize]; omega
  exact fun h => RayShape.banFork _ (GuardPair.cancel h)

theorem termGood (hk : 6 ≤ k) (w : Many k W) : Game k (Many k) (term k W) :=
  ⟨_,_,_,⟨TrioNext.law.refl _,TrioNext.law.refl _⟩,w,JointWarm.mid hk,JointWarm.mid hk⟩

theorem longer (eq : k = leaves-1) (opt : Opt (Trio.initial+5) (Game k (Bare k)) xs) :
    ∃ ys, Play (Trio.initial+4) ys ∧ (∀ x ∈ ys, Game k (Many k) x) ∧
      xs.length+1 < ys.length := by
  have hk : 6 ≤ k := by subst k; decide
  have tt : Trio.initial = 3*k+8 := by subst k; decide
  have z := sizes k
  obtain ⟨x,ts,rfl,h⟩ := bareRow eq opt
  have v := edgeBig hk
  have u := sideBig hk
  obtain ⟨f,g,fs,gs,a,b,c⟩ := extra hk
  obtain ⟨ys,p,m,l,_⟩ := LeastUpper.fixedTransfer (t:=Trio.initial+7)
    v.1.1.1.1 h.1 h.2.1 (by omega)
  have block {W} (w : Many k W) (n : ¬ E W (edge k)) (y) (i : y ∈ ys) :
      ¬ Match (term k W) y := UpperSteps.avoid w.1.1.1.1 (UpperSteps.termFixed hk _) (m y i) n
  have later (y) (i : y ∈ ys) : Game k (Many k) y := by
    obtain ⟨T,V,h,t,j⟩ := m y i
    exact ⟨_,_,_,h,v,t,j⟩
  refine ⟨term k (side k)::term k (splitTree k)::term k (pathTree k)::ys,?_,
    List.forall_mem_cons.mpr ⟨termGood hk u,List.forall_mem_cons.mpr
      ⟨termGood hk f,List.forall_mem_cons.mpr ⟨termGood hk g,later⟩⟩⟩,
    by simp only [List.length_cons]; omega⟩
  refine ⟨?_,?_,?_,?_,?_,block g (noSmall (by omega)),p⟩
  · rw [term,cost3,jSize]; omega
  · intro y i
    rcases List.mem_cons.mp i with rfl|i
    · exact UpperSteps.avoid u.1.1.1.1 (UpperSteps.termFixed hk _) (UpperSteps.termFixed hk _) a
    rcases List.mem_cons.mp i with rfl|i
    · exact UpperSteps.avoid u.1.1.1.1 (UpperSteps.termFixed hk _) (UpperSteps.termFixed hk _) b
    exact block u (UpperSteps.separate k) y i
  · rw [term,cost3,jSize]; omega
  · intro y i
    rcases List.mem_cons.mp i with rfl|i
    · exact UpperSteps.avoid f.1.1.1.1 (UpperSteps.termFixed hk _) (UpperSteps.termFixed hk _) c
    exact block f (noSmall (by omega)) y i
  rw [term,cost3,jSize]; omega

#print axioms noFork
#print axioms extra
#print axioms termGood
#print axioms longer
end TreeThree.SideSteps
end
