import TreeThree.InsideBase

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

theorem doubleEdge : E OuterReserveObstruction.forkEdges (fork (chain 1) (chain 1)) := by
  apply (NativeBranches.exact ..).mp
  apply (NativeBranches.constructorLaw ..).mpr
  refine .inl ⟨rfl,id,fun _ _ e => e,?_⟩
  intro i
  have h : NativeBranches.Enters SortedFans.edgeTree (NativeAddresses.present (chain 1)) := by
    apply (NativeBranches.exact ..).mpr
    apply ProfileTrees.law.trans _ (RayShape.forth _)
    apply TrioNext.reverse (edge (by exact le_rfl))
    exact (RayShape.chainSize 1).trans rfl
  rcases (by decide : ∀ j : Fin 2, j=0 ∨ j=1) i with rfl|rfl <;> exact h

theorem combSafe (hn : 5 ≤ n) (w : Word) : Safe n (graft (n+1) (tree w)) := by
  have low : ¬ E (StarWarm.A (n+1)) (tree w) :=
    fun e => StarWarm.combLow w (ProfileTrees.law.trans (StarWarm.more (by omega)) e)
  refine ⟨StarWarm.noLarger low,?_⟩
  rintro (m|m|m)
  · exact OneSpare.noTwo (by simp) low m
  · exact StarWarm.combLow w (StarWarm.reflect m)
  apply OuterReserveObstruction.avoidsFork (CombLevels.letters w)
  exact (NativeBranches.exact ..).mpr (ProfileTrees.law.trans doubleEdge (StarWarm.reflect m))

theorem Clear.terminal (hn : 5 ≤ n) (f : Fin (n+2) → Tree 1) :
    Clear n (InsideTerminal.terminal f) := by
  have h := combSafe hn (InsideTerminal.word f)
  refine ⟨h.1,h.2,fun e => ?_⟩
  have l : CombLevels.forks (word n) ≤ CombLevels.forks (InsideTerminal.word f) :=
    CombLevels.forkMono (StarWarm.reflect e)
  rw [InsideTerminal.depth,word,CombLevels.forks,List.length_replicate] at l
  omega

theorem guardBig (hn : 5 ≤ n) : Big (n+1) (guard n) := by
  refine ⟨⟨MixedWarm.extend (edge ?_), (combSafe hn (word n)).1⟩,?_⟩
  · rw [wordSize]; omega
  have := markerSizes n
  omega

#print axioms doubleEdge
#print axioms combSafe
#print axioms Clear.terminal
#print axioms guardBig
end TreeThree.Inside
end
