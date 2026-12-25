import TreeThree.AfterSpikeImage

/-! An embedding of images recovers an embedding of the old pairs. -/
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

open ArmReplay (stem stemIn stemSize)
variable {c : Encoder n C} {a b : Frame}

private theorem stripPack (e : E (stem (pack (spike n) T V) p)
    (stem (pack (spike n) U W) q)) : E (pack (spike n) T V) (pack (spike n) U W) := by
  have h := ProfileTrees.law.trans (stemIn _ _) e
  clear e
  induction q with
  | zero => exact h
  | succ _ ih => exact ih (SecondLift.branchDive (by decide : 2 ≤ 3) h)

private theorem noShort (v : Big (n+1) V) (m : Input n C V) :
    ¬ E (stem (c.f V) 3) (m1 n) := by
  apply noSmall
  have := (c.good _ v m).2.1.2
  rw [stemSize,(markerSizes n).2.2.1]
  omega

private theorem noLong (v : Big (n+1) V) (m : Input n C V) :
    ¬ E (m1 n) (stem (c.f V) 3) := by
  intro e
  have h : E (m1 n) (c.f V) := SecondLift.branchDive (by omega)
    (SecondLift.branchDive (by omega) (SecondLift.branchDive (by omega) e))
  exact (c.good _ v m).1.2 (.inr (.inr h))

theorem Render.back (hn : 5 ≤ n) (l : Render c x a) (r : Render c y b)
    (e : Match (frameRow n a p) (frameRow n b q)) : Match x y := by
  obtain ⟨ta,vb,_,miss,_⟩ := r.valid hn q
  rcases PairStart.compare (by omega : 6 ≤ n+1) ta vb e with ⟨u,w⟩|⟨u,_⟩
  · cases l with
    | single g t v _ m =>
      cases r with
      | single f _ z _ k =>
        exact Both.wrap g f (ProfileTrees.law.refl _) (.inl ⟨ArmReplay.stemCancel u,
          c.back _ _ v m z k (SecondLift.upCancel
            (SecondLift.upCancel (SecondLift.upCancel w)))⟩)
      | both => exact (noShort (c:=c) v m w).elim
    | both g _ _ _ _ =>
      cases r with
      | single _ _ z _ k => exact (noLong (c:=c) z k w).elim
      | both f _ _ i j =>
        exact Both.wrap g f (ProfileTrees.law.refl _) (MixPair.reflect i j (stripPack u))
  exact (miss (ProfileTrees.law.trans (l.valid hn p).2.2.1 u)).elim

#print axioms Render.back
end TreeThree.AfterSpike
end
