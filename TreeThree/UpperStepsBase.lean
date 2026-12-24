import TreeThree.OneCoverTwo

/-! After ZYY in the strict part all uppers lie above U(E).
The next upper cannot be left at that minimum. -/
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

def After (k : Nat) (W : Tree 1) :=
  top k W ∧ ¬ E (bush (k+3)) W ∧ E (up (B k)) W

theorem afterOf (hk : 6 ≤ k) (w : top k W) (l : (B k).n < W.n)
    (z : ¬ E (bush (k+3)) W) : After k W := by
  refine ⟨w,z,?_⟩
  by_contra no
  obtain ⟨r,u,p⟩ := UpperStar.star hk w.1 w.2 no
  have sz := ProfileTrees.mono u
  rw [bSize] at l
  rw [bushSize] at sz
  exact z (ProfileTrees.law.trans (more (by omega : k+3 ≤ k+2+r)) p)

theorem actual (hk : 6 ≤ k) (g : Both z (start k)) :
    Live (Strict k) [z] = Game k (After k) := by
  funext x
  apply propext
  constructor
  · rintro ⟨⟨⟨W,T,V,f,w,t,v⟩,r⟩,m⟩
    have l := (MiddleCut.raised f w t v).mp r
    exact ⟨_,_,_,f,afterOf hk w l (fun h => m z (.head _)
      (TrioNext.law.trans g.1 (TrioNext.law.trans (MixOrder.vec h t.1 v.1) f.2))),t,v⟩
  rintro ⟨W,T,V,f,⟨w,m,u⟩,t,v⟩
  have l := ProfileTrees.mono u
  rw [upSize] at l
  refine ⟨⟨⟨_,_,_,f,w,t,v⟩,(MiddleCut.raised f w t v).mpr (by omega)⟩,?_⟩
  intro y i e
  rw [List.mem_singleton.mp i] at e
  obtain ⟨a,_,h⟩ := TrioNext.law.trans g.2 (TrioNext.law.trans e f.1)
  have hit := h 0
  have z' : E (B k) (bush (k+3)) := more (by omega)
  rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) (a 0) with l|l|l <;> rw [l] at hit
  · exact m hit
  · exact t.2 (ProfileTrees.law.trans z' hit)
  exact v.2 (ProfileTrees.law.trans z' hit)

theorem base (hk : 6 ≤ k) : After k (up (B k)) := by
  obtain ⟨e,_,y⟩ := JointWarm.above hk
  refine ⟨⟨e,y⟩,?_,ProfileTrees.law.refl _⟩
  intro z
  exact noSmall (by rw [bushSize,bSize]; omega : (B k).n < (bush (k+3)).n)
    (SecondLift.branchDive (by omega : 2 ≤ k+3) z)

theorem above (hk : 6 ≤ k) (a : After k W) : After k (up W) :=
  ⟨⟨ProfileTrees.law.trans a.1.1 (upIn _), fun e =>
     a.1.2 (SecondLift.branchDive (by omega : 2 ≤ k+1) e)⟩,
    fun e => a.2.1 (SecondLift.branchDive (by omega : 2 ≤ k+3) e),
    ProfileTrees.law.trans a.2.2 (upIn _)⟩

theorem domain (hk : 6 ≤ k) : Domain k (up (B k)) (After k) where
  base := base hk
  small := by rw [upSize,bSize]; omega
  good := fun w => ⟨w.1,w.2.2⟩
  close := fun w u e =>
    ⟨⟨ProfileTrees.law.trans (upIn _) u, fun h => w.1.2 (ProfileTrees.law.trans h e)⟩,
      fun h => w.2.1 (ProfileTrees.law.trans h e),u⟩

#print axioms afterOf
#print axioms actual
#print axioms base
#print axioms above
#print axioms domain
end TreeThree.UpperSteps
end
