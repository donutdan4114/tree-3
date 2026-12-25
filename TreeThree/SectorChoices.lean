import TreeThree.SectorDomain

/-! With the outside size restriction, the only two affordable types
are the fifth row or a spike row using the full sixth allowance. -/
noncomputable section
namespace TreeThree.AfterSpike
open TreeResearch
open ProfileTrees (E)
open QuadPhase (Trio Match cost)
open MixOrder (Both)
open PairStart (Big row)
open StrictSeeds (spike)
open Inside (m0 markerSizes)
open UnaryWarm (bSize cost3)
variable {n : Nat} {A : Tree 1} {x : Trio}

def OutsideLarge (n : Nat) (A : Tree 1) (x : Trio) :=
  ∀ T V, Both x (row (n+1) T V) → Big (n+1) T → Big (n+1) V →
    ¬ Markers n A V → n+10 ≤ V.n

private theorem lowChoices (hn : 5 ≤ n)
    (prior : Big (n+1) A ∧ Free n A ∧ A.n = n+8) (m : Four n A x)
    (p : cost x ≤ 3*(n+4)+7) (w : OutsideLarge n A x) :
    Match (row (n+1) (m0 n) A) x ∨
    (cost x = 3*(n+4)+7 ∧ ∃ T, Both x (row (n+1) (spike n) T) ∧
      Big (n+1) T ∧ Free n T ∧ ¬ E A T ∧ T.n = n+10) := by
  have an := prior.2.2
  obtain ⟨U,V,g,u,v,free⟩ := (openSlot hn).mp m.1
  have price := g.price
  rw [bSize] at price
  have small := u.2
  have bound : n+8 ≤ V.n := by
    by_cases hit : E A V
    · exact an ▸ ProfileTrees.mono hit
    have l := w U V g u v (fun a => a.elim free.1 (fun b => b.elim free.2 hit))
    omega
  have first : E (spike n) U ∨ E (m0 n) U := by
    by_contra neg
    have no : ¬ E A U := StarWarm.noSmall (by omega)
    have l := w V U (Inside.swap g) v u
      (fun a => a.elim (fun z => neg (.inl z)) (fun b => b.elim (fun z => neg (.inr z)) no))
    omega
  by_cases hit : E A V
  · left
    rcases first with z|z
    · exact (m.2 (TrioNext.law.trans (MixOrder.vec (ProfileTrees.law.refl _) z hit) g.2)).elim
    exact TrioNext.law.trans (MixOrder.vec (ProfileTrees.law.refl _) z hit) g.2
  right
  have l := w U V g u v (fun a => a.elim free.1 (fun b => b.elim free.2 hit))
  have z : E (spike n) U :=
    first.resolve_right (StarWarm.noSmall (by rw [(markerSizes n).2.1]; omega))
  have r := TrioNext.reverse z (by rw [spikeSize]; omega)
  exact ⟨by omega,V,⟨TrioNext.law.trans g.1 (MixOrder.vec (ProfileTrees.law.refl _) r
    (ProfileTrees.law.refl _)),TrioNext.law.trans
    (MixOrder.vec (ProfileTrees.law.refl _) z (ProfileTrees.law.refl _)) g.2⟩,
    v,free,hit,by omega⟩

theorem chooseFifth (hn : 5 ≤ n) (a : Big (n+1) A) (af : Free n A) (an : A.n = n+8)
    (m : Four n A x) (p : cost x ≤ 3*(n+4)+6) (w : OutsideLarge n A x) :
    Both x (row (n+1) (m0 n) A) := by
  have hit := (lowChoices hn ⟨a,af,an⟩ m (by omega) w).resolve_right (fun h => by have := h.1; omega)
  have fee : cost (row (n+1) (m0 n) A) = 3*(n+4)+6 := by
    rw [row,cost3,bSize,(markerSizes n).2.1,an]
    omega
  exact ⟨TagTail.reverseMatch hit (le_antisymm (TrioNext.mono hit) (by omega)),hit⟩

theorem chooseSixth (hn : 5 ≤ n) (a : Big (n+1) A) (af : Free n A) (an : A.n = n+8)
    (m : Five n A x) (p : cost x ≤ 3*(n+4)+7) (w : OutsideLarge n A x) :
    ∃ T, Both x (row (n+1) (spike n) T) ∧ Big (n+1) T ∧ Free n T ∧ ¬ E A T ∧ T.n = n+10 := by
  exact ((lowChoices hn ⟨a,af,an⟩ m.1 p w).resolve_left m.2).2

#print axioms chooseFifth
#print axioms chooseSixth
end TreeThree.AfterSpike
end
