import TreeThree.DelayFirst

/-! Pairs above a free arm and the two markers are upward closed in the residual. -/
noncomputable section
namespace TreeThree.AfterSpike
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (node project child align tip tipIn chain bush up upIn upSize edge)
open GuardPair (fork forkSize left right)
open StarWarm (B J graft arms leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open MixOrder (Both)
open PairStart (Big row)
open StrictSeeds (spike)
open MixPair (pack packSize)
open Inside (Rest Safe m0 m1 markerSizes)
open AfterSpikeCode (Input)
open TrioNext (Opt)
variable {n s t p q : Nat} {C T V W U X Y : Tree 1} {x y z : Trio} {xs : List Trio}

variable {A D : Tree 1}

def Small (n : Nat) (A : Tree 1) := Big (n+1) A ∧ Free n A ∧ A.n ≤ n+7

def Over (n : Nat) (A T : Tree 1) :=
  E (spike n) T ∨ E (m0 n) T ∨ (E A T ∧ A.n < T.n)

def High (n : Nat) (A : Tree 1) (x : Trio) :=
  ∃ T V, Both x (row (n+1) T V) ∧ Big (n+1) T ∧ Big (n+1) V ∧ Over n A T ∧ Over n A V

theorem placed (hn : 5 ≤ n) (a : Small n A)
    (o : Opt (3*(n+4)+4) (Remaining n) xs) :
    Profile.Present Match xs (row (n+1) (spike n) A) := by
  have m := (remaining hn (spikeBig hn) a.1 a.2.1.1).mpr (fun _ => a.2.1.2)
  apply o.maxed.initial TrioNext.law m
  rw [row,cost3,bSize,spikeSize]
  have := a.2.2
  omega

theorem squarePlaced (hn : 5 ≤ n) (o : Opt (3*(n+4)+4) (Remaining n) xs) :
    Profile.Present Match xs (square n) := by
  have m := (InsideWarm.markers hn).2.1
  have a := (InsideWarm.exclusions hn).1
  apply o.maxed.initial TrioNext.law ((remaining hn m m a).mpr (fun z => (a z).elim))
  rw [row,cost3,bSize,(markerSizes n).2.1]
  omega

theorem Over.map (h : Over n A T) (e : E T V) : Over n A V := by
  rcases h with u|u|⟨u,v⟩
  · exact .inl (ProfileTrees.law.trans u e)
  · exact .inr (.inl (ProfileTrees.law.trans u e))
  exact .inr (.inr ⟨ProfileTrees.law.trans u e,v.trans_le (ProfileTrees.mono e)⟩)

theorem Over.down (h : Over n A T) (e : E D A) : Over n D T := by
  rcases h with u|u|⟨u,v⟩
  · exact .inl u
  · exact .inr (.inl u)
  exact .inr (.inr ⟨ProfileTrees.law.trans e u,(ProfileTrees.mono e).trans_lt v⟩)

theorem Over.ban (h : Over n A T) (a : Free n A) : ¬ E T A := by
  intro e
  rcases h.map e with u|u|⟨_,v⟩
  · exact a.1 u
  · exact a.2 u
  exact (lt_irrefl _ v)

theorem High.down (h : High n A x) (e : E D A) : High n D x := by
  obtain ⟨_,_,g,t,v,u,w⟩ := h
  exact ⟨_,_,g,t,v,u.down e,w.down e⟩

theorem High.map (hn : 5 ≤ n) (h : High n A x) (e : Match x y) (m : Remaining n y) :
    High n A y := by
  obtain ⟨_,_,g,_,_,u,w⟩ := h
  obtain ⟨T,V,p,t,v,_⟩ := (classify hn).mp m
  have hit := TrioNext.law.trans g.2 (TrioNext.law.trans e p.1)
  refine ⟨T,V,p,t,v,?_⟩
  rcases PairStart.compare (by omega : 6 ≤ n+1) t v hit with a|a
  · exact ⟨u.map a.1,w.map a.2⟩
  exact ⟨w.map a.2,u.map a.1⟩

#print axioms placed
#print axioms squarePlaced
#print axioms Over.map
#print axioms Over.down
#print axioms Over.ban
#print axioms High.down
#print axioms High.map
end TreeThree.AfterSpike
end
