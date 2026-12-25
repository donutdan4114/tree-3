import TreeThree.SectorPivot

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

/-- After reaching a proper predecessor, the entire suffix stays in place.
Before that point the guard decides which terms need to move. -/
inductive Moved (P J : Trio → Prop) (n : Nat) (A C : Tree 1) (x : Trio) : Trio → Prop
  | keep (m : P x) (z : ¬ J x) (miss : ¬ Match (row (n+1) A C) x) : Moved P J n A C x x
  | send {T V} (g : Both x (row (n+1) T V)) (t : Big (n+1) T) (v : Big (n+1) V)
      (u : ¬ E (guard n C) T) (w : ¬ E (guard n C) V) :
      Moved P J n A C x (row (n+1) A (box n C T V))

theorem Pivot.shift (b : Pivot n s P S J A C) (m : P x) (avoid : ¬ Match (row (n+1) A C) x)
    (p : ¬ Proper n A x) : ∃ y, Moved P J n A C x y ∧ (y = x → ¬ Reach n A x) := by
  obtain ⟨T,V,g,t,v,no,_⟩ := (classify b.hn).mp (b.base m)
  by_cases u : E (guard n C) T
  · obtain ⟨r,z⟩ := b.steady m g t v avoid p u
    exact ⟨_,.keep m z avoid,fun _ => r⟩
  refine ⟨_,.send g t v u (fun e => no (ProfileTrees.law.trans (left _ _) e)),?_⟩
  intro e
  have l := congrArg cost e
  rw [g.price,row,cost3,boxSize] at l
  omega

theorem Moved.info (b : Pivot n s P S J A C) (h : Moved P J n A C x y) :
    P y ∧ ¬ J y ∧ cost y ≤ cost x + (s+3) := by
  cases h with
  | keep m z _ => exact ⟨m,z,by omega⟩
  | send g t v _ _ =>
    have big := boxBig b.hn b.c t v
    have a := b.free b.a big b.outside
    refine ⟨a,b.low a ⟨_,_,
      ⟨TrioNext.law.refl _,TrioNext.law.refl _⟩,b.a,big,ProfileTrees.law.refl _⟩,?_⟩
    have := b.fit
    rw [g.price,row,cost3,boxSize]
    omega

theorem Moved.back {i j : Trio} (b : Pivot n s P S J A C) (h : Moved P J n A C x i)
    (r : i = x → ¬ Reach n A x) (k : Moved P J n A C y j) (e : Match i j) : Match x y := by
  have hn := b.hn
  cases h with
  | keep m _ _ =>
    cases k with
    | keep _ _ _ => exact e
    | send _ t v _ _ => exact (r rfl (entered hn b.a (boxBig hn b.c t v) (b.base m) e)).elim
  | @send T V g t v _ _ =>
    cases k with
    | keep _ _ z =>
      have c : E C (box n C T V) := ProfileTrees.law.trans (right _ _) (child ![guard n C,T,V] 0)
      exact (z (TrioNext.law.trans (MixOrder.vec (ProfileTrees.law.refl _)
        (ProfileTrees.law.refl _) c) e)).elim
    | send g' u w l d =>
      rcases PairStart.compare (by omega : 6 ≤ n+1) b.a (boxBig hn b.c u w) e with a|a
      · exact TrioNext.law.trans g.1 (TrioNext.law.trans
          (MixOrder.either (ProfileTrees.law.refl _) (MixPair.reflect l d a.2)) g'.2)
      exact (b.outside (b.grow b.spike (ProfileTrees.law.trans (spikeBox ..) a.2))).elim

#print axioms Pivot.shift
#print axioms Moved.info
#print axioms Moved.back
end TreeThree.AfterSpike
end
