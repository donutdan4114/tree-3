import TreeThree.MiddleLength

/-! With only two spare vertices, four initial pairs of proper
extensions are enough to fit the degree-six supply. -/
noncomputable section
namespace TreeThree.PairStart
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (bush bushSize up upIn upSize)
open StarWarm (B J leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open TrioMore (Three)
open TrioNext (Opt Live)
open MixOrder (Both)
open MarkedCut (Product top mid Later)
variable {k s r : Nat} {C D W T V : Tree 1} {x y z p : Trio}
  {pre xs ys ws : List Trio}
open MiddleCut (Pairs bTop literal)
open MiddleSingle (Large Single Tall tall line)
open RayShape (chain chainSize)
open StarWarm (graft price reflect noLarger)

def aa (k : Nat) := graft k (chain 2)
def ff (k : Nat) := graft k (bush 2)
def dd (k : Nat) := up (J k)
def row (k : Nat) (T V : Tree 1) : Trio := ![B k,T,V]
def Big (k : Nat) (T : Tree 1) := mid k T ∧ k+3 < T.n

theorem graftBig (hk : 6 ≤ k) (a : 3 ≤ T.n) (l : ¬ E (bush 7) T) :
    Big k (graft k T) := by
  have m : ¬ E (bush (k+1)) T := fun h =>
    l (ProfileTrees.law.trans (StarWarm.more (by omega)) h)
  exact ⟨⟨(MixedWarm.kitY hk).hit T (by omega),noLarger m⟩,by rw [price]; omega⟩

theorem first (hk : 6 ≤ k) : Big k (aa k) ∧ Big k (ff k) ∧ Big k (dd k) := by
  refine ⟨graftBig hk (by simp) (StarWarm.smallNo (by simp)),
    graftBig hk (by simp) (StarWarm.smallNo (by simp)),?_⟩
  exact ⟨JointWarm.Middle.raise hk (JointWarm.mid hk),by rw [dd,upSize,jSize]; omega⟩

theorem ok (hk : 6 ≤ k) (t : Big k T) (v : Big k V) : Large k (row k T V) :=
  ⟨literal hk ⟨TrioNext.law.refl _,TrioNext.law.refl _⟩ t.1 v.1,
    ⟨1,2,by decide,t.2,v.2⟩⟩

theorem compare (hk : 6 ≤ k) (t : Big k T) (v : Big k V)
    (e : Match (row k C D) (row k T V)) :
    (E C T ∧ E D V) ∨ (E C V ∧ E D T) :=
  ((MarkedCut.order (bTop hk) t.1 v.1).mp e).2

theorem small (k) : (aa k).n = k+4 ∧ (ff k).n = k+4 ∧ (dd k).n = k+4 := by
  rw [aa,ff,dd,price,price,bushSize,chainSize,upSize,jSize]
  omega

theorem avoid (hk : 6 ≤ k) : ¬ E (aa k) (ff k) ∧ ¬ E (aa k) (dd k) ∧
    ¬ E (ff k) (dd k) ∧ ¬ E (up (aa k)) (dd k) := by
  obtain ⟨a,f,d⟩ := small k
  refine ⟨fun e => RayShape.banPath _ (reflect e),?_,?_,noSmall (by rw [upSize,a,d]; omega)⟩
  · intro h
    exact noSmall (by rw [jSize,a]; omega : (J k).n < (aa k).n)
      (SecondLift.branchDive (by omega : 2 ≤ k+1) h)
  intro h
  exact noSmall (by rw [jSize,f]; omega : (J k).n < (ff k).n)
    (SecondLift.branchDive (by omega : 2 ≤ k+1) h)

#print axioms graftBig
#print axioms first
#print axioms ok
#print axioms compare
#print axioms small
#print axioms avoid
end TreeThree.PairStart
end
