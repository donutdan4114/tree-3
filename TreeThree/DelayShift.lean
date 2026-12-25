import TreeThree.DelayBox

/-! Compare terms before and after translation under the guard. -/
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

/-- After reaching a proper predecessor, the entire suffix stays in place.
Before that point the guard decides which terms need to move. -/
inductive Shift (n : Nat) (A C : Tree 1) (x : Trio) : Trio → Prop
  | keep (m : Remaining n x) (z : Stopped n A x) : Shift n A C x x
  | send {T V} (g : Both x (row (n+1) T V)) (t : Big (n+1) T) (v : Big (n+1) V)
      (u : ¬ E (guard n C) T) (w : ¬ E (guard n C) V) :
      Shift n A C x (row (n+1) A (box n C T V))

theorem Gate.shift (b : Gate n s A C) (m : Remaining n x) (avoid : ¬ Match (row (n+1) A C) x)
    (p : ¬ Proper n A x) : ∃ y, Shift n A C x y ∧ (y = x → ¬ Reach n A x) := by
  obtain ⟨T,V,g,t,v,no,f⟩ := (classify b.hn).mp m
  by_cases u : E (guard n C) T
  · obtain ⟨r,z⟩ := b.blocked g t v no f avoid p u
    exact ⟨_,.keep m z,fun _ => r⟩
  refine ⟨_,.send g t v u (fun e => no (ProfileTrees.law.trans (left _ _) e)),?_⟩
  intro e
  have l := congrArg cost e
  rw [g.price,row,cost3,boxSize] at l
  omega

theorem Shift.info (b : Gate n s A C) (h : Shift n A C x y) :
    Remaining n y ∧ ¬ High n A y ∧ cost y ≤ cost x + (s+3) := by
  cases h with
  | keep m z => exact ⟨m,z.1,by omega⟩
  | send g t v _ _ =>
    have big := boxBig b.hn b.c t v
    refine ⟨freeRow b.hn b.a big,Reach.low b.hn b.a.2.1 ⟨_,_,
      ⟨TrioNext.law.refl _,TrioNext.law.refl _⟩,b.a.1,big,ProfileTrees.law.refl _⟩,?_⟩
    have := b.fit
    rw [g.price,row,cost3,boxSize]
    omega

theorem Shift.back {i j : Trio} (b : Gate n s A C) (h : Shift n A C x i)
    (r : i = x → ¬ Reach n A x) (k : Shift n A C y j) (e : Match i j) : Match x y := by
  have hn := b.hn
  cases h with
  | keep m _ =>
    cases k with
    | keep _ _ => exact e
    | send _ t v _ _ => exact (r rfl (entered hn b.a.1 (boxBig hn b.c t v) m e)).elim
  | send g t v _ _ =>
    cases k with
    | keep _ z => exact (z.2 _ (boxBig hn b.c t v) (spikeBox ..) e).elim
    | send g' u w l d =>
      rcases PairStart.compare (by omega : 6 ≤ n+1) b.a.1 (boxBig hn b.c u w) e with a|a
      · exact TrioNext.law.trans g.1 (TrioNext.law.trans
          (MixOrder.either (ProfileTrees.law.refl _) (MixPair.reflect l d a.2)) g'.2)
      exact (b.a.2.1.1 (ProfileTrees.law.trans (spikeBox ..) a.2)).elim

def Filler (n : Nat) (A C : Tree 1) (x : Trio) :=
  ∃ W, x = row (n+1) A W ∧ Big (n+1) W ∧ E (spike n) W ∧ ∀ T V,
    ¬ E (guard n C) T → ¬ E (guard n C) V → ¬ E W (box n C T V)

theorem Shift.reject (b : Gate n s A C) (h : Shift n A C x y) (f : Filler n A C z) :
    ¬ Match z y := by
  have hn := b.hn
  obtain ⟨W,rfl,w,a,m⟩ := f
  cases h with
  | keep _ q => exact q.2 _ w a
  | send _ t v u d =>
    intro e
    rcases PairStart.compare (by omega : 6 ≤ n+1) b.a.1 (boxBig hn b.c t v) e with p|p
    · exact m _ _ u d p.2
    exact b.a.2.1.1 (ProfileTrees.law.trans a p.2)

#print axioms Gate.shift
#print axioms Shift.info
#print axioms Shift.back
#print axioms Shift.reject
end TreeThree.AfterSpike
end
