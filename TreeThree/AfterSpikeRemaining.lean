import TreeThree.AfterSpikeForced

/-! Describe the exact domain after the two compulsory pairs. -/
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

/-- Take the spike-avoiding component second. The new ban is active
exactly when the other component takes the spike. -/
theorem remaining (hn : 5 ≤ n) (t : Big (n+1) T) (v : Big (n+1) V)
    (no : ¬ E (spike n) V) :
    Remaining n (row (n+1) T V) ↔ (E (spike n) T → ¬ E (m0 n) V) := by
  constructor
  · exact fun h u w => h.2 (MixOrder.vec (ProfileTrees.law.refl _) u w)
  intro h
  refine ⟨(Inside.rest hn _ _ t v).mpr (.inr no),?_⟩
  intro e
  rcases PairStart.compare (by omega : 6 ≤ n+1) t v (C:=spike n) (D:=m0 n) e with a|a
  · exact h a.1 a.2
  exact no a.1

theorem classify (hn : 5 ≤ n) : Remaining n x ↔
    ∃ T V, Both x (row (n+1) T V) ∧ Big (n+1) T ∧ Big (n+1) V ∧
      ¬ E (spike n) V ∧ (E (spike n) T → ¬ E (m0 n) V) := by
  constructor
  · intro h
    obtain ⟨T,V,g,t,v,miss⟩ := InsideNext.orient h.1
    exact ⟨T,V,g,t,v,miss,fun u w => h.2 (TrioNext.law.trans
      (MixOrder.vec (ProfileTrees.law.refl _) u w) g.2)⟩
  rintro ⟨T,V,g,t,v,miss,r⟩
  obtain ⟨⟨_,a⟩,b⟩ := (remaining hn t v miss).mpr r
  refine ⟨⟨⟨?_,?_⟩,fun e => a (TrioNext.law.trans e g.1)⟩,fun e => b (TrioNext.law.trans e g.1)⟩
  · rw [LeastUpper.pairsEq (by omega : 6 ≤ n+1)]
    exact ⟨T,V,g,t.1,v.1⟩
  exact (MiddleSingle.tall g).mpr ⟨t.2,v.2⟩

#print axioms remaining
#print axioms classify
end TreeThree.AfterSpike
end
