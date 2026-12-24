import TreeThree.InsideMarkers

noncomputable section
namespace TreeThree.Inside
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (node project align tip tipIn chain bush up upIn upSize edge)
open GuardPair (fork forkSize)
open StarWarm (B J graft arms leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open MixOrder (Both)
open PairStart (Big row)
open MiddleSingle (Large)
open StrictSeeds (spike form)
open CombLevels (Word tree)
variable {n d : Nat} {T V W U X Y : Tree 1} {x y : Trio}

open ArmReplay (stem stemSize stemIn)
variable {i j : Fin 4} {p q : Nat}

def side (i : Fin 4) := graft i.val (chain (3-i.val))
def tag (n : Nat) (i : Fin 4) := fork (guard n) (side i)
def label (n : Nat) (i : Fin 4) (T : Tree 1) (j : Nat) := stem (fork (tag n i) T) j

theorem sideSize (i) : (side i).n = 5 := by
  rw [side,StarWarm.price,RayShape.chainSize]
  omega

theorem tagSize (n i) : (tag n i).n = 3*n+15 := by
  rw [tag,forkSize,sideSize,(markerSizes n).2.2.2]; omega

theorem labelSize (n i T j) : (label n i T j).n = 3*n+16+T.n+j := by
  rw [label,stemSize,forkSize,tagSize]; omega

theorem identity (e : E (tag n i) (tag n j)) : i=j := by
  have h : E (side i) (side j) := GuardPair.cancel e
  have r := TrioNext.reverse h ((sideSize i).trans (sideSize j).symm)
  have a : i.val+1 ≤ j.val+1 := RayShape.arity h ((sideSize j).trans (sideSize i).symm).le
  have b : j.val+1 ≤ i.val+1 := RayShape.arity r ((sideSize i).trans (sideSize j).symm).le
  omega

theorem tiny (hn : 5 ≤ n) (small : T.n ≤ 5) : Clear n T :=
  Clear.small (noSmall (by rw [jSize]; omega)) (noSmall (by rw [bSize]; omega))

theorem Safe.fork (hn : 5 ≤ n) (a : Safe n T) (b : Safe n V) : Safe n (GuardPair.fork T V) := by
  apply Safe.node (by omega : 2 < n+2)
  intro i
  rcases (by decide : ∀ j : Fin 2, j=0 ∨ j=1) i with rfl|rfl
  · exact a
  exact b

theorem safeLabel (hn : 5 ≤ n) (c : Clear n T) : Safe n (label n i T p) := by
  induction p with
  | zero =>
    have t := tiny hn (sideSize i).le
    exact Safe.fork hn (Safe.fork hn (combSafe hn (word n)) ⟨t.1,t.2.1⟩) ⟨c.1,c.2.1⟩
  | succ p ih => exact Safe.node (by omega : 1 < n+2) (fun _ => ih)

theorem bigLabel (hn : 5 ≤ n) (c : Clear n T) : Big (n+1) (label n i T p) := by
  have h : E (guard n) (label n i T p) :=
    ProfileTrees.law.trans (GuardPair.left _ _) (MiddlePacket.inSlot _ _ _)
  refine ⟨⟨ProfileTrees.law.trans (guardBig hn).1.1 h,(safeLabel hn c).1⟩,?_⟩
  rw [labelSize]; omega

theorem unpad (e : E (label n i T p) (label n j V q)) :
    E (fork (tag n i) T) (fork (tag n j) V) := by
  have a := ProfileTrees.law.trans (stemIn _ p) e
  clear e
  induction q with
  | zero => exact a
  | succ k ih => exact ih (GuardPair.dive a)

theorem labelBack (c : Clear n V) (e : E (label n i T p) (label n j V q)) :
    i=j ∧ E T V := by
  have a := unpad e
  have h : ¬ E (tag n i) V :=
    fun z => c.2.2 (ProfileTrees.law.trans (GuardPair.left _ _) z)
  have l : i=j := by
    rcases project a with ⟨f,_,m⟩|⟨l,d⟩
    · have u := m 0
      rcases (by decide : ∀ k : Fin 2, k=0 ∨ k=1) (f 0) with t|t <;> rw [t] at u
      · exact identity u
      exact (h u).elim
    rcases (by decide : ∀ k : Fin 2, k=0 ∨ k=1) l with rfl|rfl
    · have bad : (fork (tag n i) T).n ≤ (tag n j).n := ProfileTrees.mono d
      rw [forkSize,tagSize,tagSize] at bad
      omega
    exact (h (ProfileTrees.law.trans (GuardPair.left _ _) d)).elim
  subst j
  exact ⟨rfl,GuardPair.cancel a⟩

#print axioms sideSize
#print axioms tagSize
#print axioms labelSize
#print axioms identity
#print axioms tiny
#print axioms Safe.fork
#print axioms safeLabel
#print axioms bigLabel
#print axioms unpad
#print axioms labelBack
end TreeThree.Inside
end
