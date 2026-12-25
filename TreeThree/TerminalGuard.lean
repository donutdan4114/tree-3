import TreeThree.TerminalEighth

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

variable {A D : Tree 1} {pre tail ys : List Trio}
variable {G : Tree 1}

/-- A compatible context and the first pair carrying the literal T. -/
structure LastSlot (n s : Nat) (A T C : Tree 1) : Prop where
  hn : 5 ≤ n
  t : Big (n+1) T
  tf : Free n T
  miss : ¬ E A T
  c : Big (n+1) C
  absent : ¬ E (spike n) C
  inClass : Larger n A T C
  fit : T.n+C.n+(n+4) ≤ s

theorem TopTail.remains (hn : 5 ≤ n) (h : TopTail n A T x) : Remaining n x :=
  (sectorSix hn).base h.1.1

theorem reachBack (hn : 5 ≤ n) (t : Big (n+1) T) (m : TopTail n A T x)
    (e : Match x y) (r : Reach n T y) : Reach n T x := by
  obtain ⟨_,V,g,_,v,p⟩ := r
  exact entered hn t v (m.remains hn) (TrioNext.law.trans e (TrioNext.law.trans g.1
    (MixOrder.vec (ProfileTrees.law.refl _) p (ProfileTrees.law.refl _))))

theorem LastSlot.guard (b : LastSlot n s A T C) :
    Big (n+1) (fork (m0 n) C) ∧ ¬ E (spike n) (fork (m0 n) C) ∧
    T.n+(fork (m0 n) C).n ≤ s+3 := by
  have hn := b.hn
  have m := (InsideWarm.markers hn).2.1
  have f := b.fit
  refine ⟨⟨MiddlePacket.forkMid (by omega) m.1 b.c.1.2,?_⟩,?_,?_⟩
  · rw [forkSize,(markerSizes n).2.1]; omega
  · intro e
    obtain ⟨i,h⟩ := Inside.down (by omega : 2 < n+2) e
    rcases (by decide : ∀ j : Fin 2, j=0 ∨ j=1) i with rfl|rfl
    · exact (InsideWarm.exclusions hn).1 h
    exact b.absent h
  rw [forkSize,(markerSizes n).2.1]
  omega

theorem LastSlot.replay (b : LastSlot n s A T C) (p : Play s (x::xs))
    (k : ∀ y ∈ xs, TopTail n A T y) (f : Both x (row (n+1) T C)) :
    ∃ ys, Play (2*s+5) ys ∧ ys.length = xs.length ∧ ∀ y ∈ ys,
      TopTail n A T y ∧ (∃ V, y = row (n+1) T V ∧ Big (n+1) V) ∧
      ∃ u ∈ xs, TopImage n T (fork (m0 n) C) u y := by
  have old : Match x (row (n+1) (fork (m0 n) C) T) :=
    TrioNext.law.trans (Inside.swap f).1
      (MixOrder.vec (ProfileTrees.law.refl _) (right _ _) (ProfileTrees.law.refl _))
  obtain ⟨g,no,l⟩ := b.guard
  obtain ⟨ys,q,len,h⟩ := replayTop T p.2.2 (fun u i =>
    (k u i).source b.hn (G:=fork (m0 n) C) (left _ _)
      (fun e => p.2.1 _ i (TrioNext.law.trans old e)))
  refine ⟨ys,TreeResearch.relax q (by omega),len,fun y j => ?_⟩
  obtain ⟨_,_,u⟩ := h y j
  obtain ⟨m,V,e,v,_⟩ := u.info b.hn b.t b.tf b.miss g no (left _ _)
  exact ⟨m,⟨V,e,v⟩,h _ j⟩

#print axioms TopTail.remains
#print axioms reachBack
#print axioms LastSlot.guard
#print axioms LastSlot.replay
end TreeThree.AfterSpike
end
