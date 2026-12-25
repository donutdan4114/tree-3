import TreeThree.TerminalGuard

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
open TrioNext (Live)
theorem LastSlot.move (b : LastSlot n s A T C) (o : Opt t (TopTail n A T) (pre ++ x::xs))
    (time : s = t+pre.length) (early : ∀ u ∈ pre, ¬ Reach n T u)
    (g : Both x (row (n+1) T C))
    (fit : ∀ y ∈ xs, ¬ Reach n T y → cost y ≤ s) :
    cost x = s ∧ ∀ y ∈ xs, Reach n T y := by
  classical
  have tail : Opt s (Live (TopTail n A T) pre) (x::xs) := time.symm ▸ o.suffix
  let z := row (n+1) T (up C)
  have hn := b.hn
  have arm : Big (n+1) (up C) :=
    ⟨JointWarm.Middle.raise (by omega) b.c.1,by have := b.c.2; rw [upSize]; omega⟩
  have live : Live (TopTail n A T) pre z := by
    have no : ¬ E (spike n) (up C) := by
      intro e
      obtain ⟨i,h⟩ := Inside.down (by omega : 1 < n+2) e
      exact b.absent h
    refine ⟨topTailFixed hn b.t b.tf b.miss arm no (growLarger b.inClass (upIn _)),?_⟩
    intro u i e
    exact early u i (entered hn b.t arm ((o.2.1 u (List.mem_append_left _ i)).remains hn) e)
  have price : cost z = cost x+1 := by
    unfold z
    rw [g.price,row,cost3,upSize]
    omega
  have sub : Match x z := TrioNext.law.trans g.1
    (MixOrder.vec (ProfileTrees.law.refl _) (ProfileTrees.law.refl _) (upIn _))
  have miss : ¬ Profile.Present Match (x::xs) z := by
    rintro ⟨y,m,e,_⟩
    rcases List.mem_cons.mp m with rfl|m
    · have := TrioNext.mono e
      omega
    exact tail.1.2.1 _ m (TrioNext.law.trans sub e)
  have block : Profile.Blocked Match cost (x::xs) s z := by
    by_contra no
    exact tail.maxed.2.2 z live ((Profile.insert TrioNext.law tail.maxed.1).mpr ⟨miss,no⟩)
  obtain ⟨j,_,gt,bound⟩ := block
  have le := tail.1.1
  have zero : j = 0 := by omega
  subst j
  refine ⟨by omega,?_⟩
  intro y m
  by_contra h
  have ready : Profile.Ready Match cost (x::xs) s y := by
    intro v q e
    rcases List.mem_cons.mp q with rfl|q
    · exact le
    exact fit v q (fun r => h (reachBack hn b.t (tail.2.1 _ (.tail _ m)).1 e r))
  have no : ¬ Match y z := fun e =>
    h (entered hn b.t arm ((tail.2.1 _ (.tail _ m)).1.remains hn) e)
  have pos : 0 < Profile.free Match cost (x::xs) s z :=
    List.countP_pos_iff.mpr ⟨y,.tail _ m,decide_eq_true ⟨ready,no⟩⟩
  exact Nat.not_le_of_lt pos bound


#print axioms LastSlot.move
end TreeThree.AfterSpike
end
