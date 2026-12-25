import TreeThree.SectorCharge

/-! High pairs must precede the outside component, even at a large allowance. -/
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
variable {P : Trio → Prop} {S : Tree 1 → Prop}
variable {J : Trio → Prop}
open TrioNext (Live)
theorem Pivot.move (b : Pivot n s P S J A C) (o : Opt t P (pre ++ x::xs))
    (time : s = t+pre.length) (early : ∀ u ∈ pre, ¬ Reach n A u)
    (g : Both x (row (n+1) A C))
    (fit : ∀ y ∈ xs, J y → cost y ≤ s) :
    cost x = s ∧ ∀ y ∈ xs, ¬ J y := by
  classical
  have tail : Opt s (Live P pre) (x::xs) := time.symm ▸ o.suffix
  let z := row (n+1) A (up C)
  have hn := b.hn
  have arm : Big (n+1) (up C) :=
    ⟨JointWarm.Middle.raise (by omega) b.c.1,by have := b.c.2; rw [upSize]; omega⟩
  have live : Live P pre z := by
    exact b.allow (fun u i => o.2.1 u (List.mem_append_left _ i)) early arm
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
  intro y m h
  have ready : Profile.Ready Match cost (x::xs) s y := by
    intro v q e
    rcases List.mem_cons.mp q with rfl|q
    · exact le
    exact fit v q (b.upper h e (tail.2.1 _ (.tail _ q)).1)
  have no : ¬ Match y z := fun e =>
    b.low (tail.2.1 _ (.tail _ m)).1 (entered hn b.a arm (b.base (tail.2.1 _ (.tail _ m)).1) e) h
  have pos : 0 < Profile.free Match cost (x::xs) s z :=
    List.countP_pos_iff.mpr ⟨y,.tail _ m,decide_eq_true ⟨ready,no⟩⟩
  exact Nat.not_le_of_lt pos bound


theorem Pivot.cut (eq : n+1 = leaves-1) (b : Pivot n (t+pre.length) P S J A C)
    (o : Opt t P (pre ++ x::xs))
    (early : ∀ u ∈ pre, ¬ Reach n A u) (g : Both x (row (n+1) A C))
    (stop : Freeze n A J xs) (supply : Supply t P J) (sh : Shrink n P J) :
    reserve ≤ 2*pre.length+t+3 ∧ ∀ y ∈ x::xs, ¬ J y := by
  have m (u) (i : u ∈ pre) := o.2.1 u (List.mem_append_left _ i)
  have tail := o.suffix
  have alive (u) (i : u ∈ xs) := tail.2.1 u (.tail _ i)
  obtain ⟨ys,q,l,k⟩ := b.play tail.1 (fun u i => (alive u i).1) g stop
  have d := b.wait eq supply o rfl q l (fun y i => (k y i).1)
  have live (y) (i : y ∈ ys) : TrioNext.Live P pre y := by
    obtain ⟨u,j,h⟩ := (k y i).2
    exact h.live b m early (alive u j)
  have := reserveSize eq
  have lt : 20*(n+8) ≤ t+pre.length := by omega
  have r := b.move o rfl early g (fun _ i h =>
    b.affordable eq lt sh tail m early q l (fun y j => (k y j).1) live i h)
  have low := b.low (tail.2.1 _ (.head _)).1 ⟨_,_,g,b.a,b.c,ProfileTrees.law.refl _⟩
  exact ⟨d,List.forall_mem_cons.mpr ⟨low,r.2⟩⟩

#print axioms Pivot.move
#print axioms Pivot.cut
end TreeThree.AfterSpike
end
