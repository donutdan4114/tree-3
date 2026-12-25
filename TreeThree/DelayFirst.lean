import TreeThree.AfterSpikeRemaining
import TreeThree.TagTailOrder

/-! The residual after a third pair, and the consequences of delaying small free arms. -/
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

/-- A component which misses both markers. -/
def Free (n : Nat) (T : Tree 1) := ¬ E (spike n) T ∧ ¬ E (m0 n) T

def square (n : Nat) := row (n+1) (m0 n) (m0 n)

def OpenSlot (n : Nat) (x : Trio) := Remaining n x ∧ ¬ Match (square n) x

theorem openSlot (hn : 5 ≤ n) : OpenSlot n x ↔
    ∃ T V, Both x (row (n+1) T V) ∧ Big (n+1) T ∧ Big (n+1) V ∧ Free n V := by
  constructor
  · rintro ⟨h,e⟩
    obtain ⟨T,V,g,t,v,no,a⟩ := (classify hn).mp h
    by_cases z : E (m0 n) V
    · exact ⟨V,T,Inside.swap g,v,t,fun u => a u z,fun w =>
        e (TrioNext.law.trans (MixOrder.vec (ProfileTrees.law.refl _) w z) g.2)⟩
    exact ⟨T,V,g,t,v,no,z⟩
  rintro ⟨T,V,g,t,v,no,a⟩
  refine ⟨(classify hn).mpr ⟨T,V,g,t,v,no,fun _ => a⟩,?_⟩
  intro e
  have h := PairStart.compare (by omega : 6 ≤ n+1) t v (C:=m0 n) (D:=m0 n)
    (TrioNext.law.trans e g.1)
  exact h.elim (fun z => a z.2) (fun z => a z.1)

/-- The exclusion proved in DelayMain from the full-horizon exchange. -/
def WideOnly (n : Nat) (x : Trio) :=
  ∀ T V, Both x (row (n+1) T V) → Big (n+1) T → Big (n+1) V → Free n V → n+8 ≤ V.n

theorem squareFromDelay (hn : 5 ≤ n) (a : Remaining n x)
    (p : cost x ≤ 3*(n+4)+4) (h : WideOnly n x) : Both x (square n) := by
  have e : Match (square n) x := by
    by_contra bad
    obtain ⟨T,V,g,t,v,no⟩ := (openSlot hn).mp ⟨a,bad⟩
    have := h T V g t v no
    have := t.2
    rw [g.price,bSize] at p
    omega
  have z : cost (square n) = 3*(n+4)+4 := by
    rw [square,row,cost3,bSize,(markerSizes n).2.1]
    omega
  exact ⟨TagTail.reverseMatch e (le_antisymm (TrioNext.mono e) (by omega)),e⟩

theorem nextFromDelay (hn : 5 ≤ n) (a : OpenSlot n x)
    (p : cost x ≤ 3*(n+4)+5) (h : WideOnly n x) :
    ∃ V, Both x (row (n+1) (spike n) V) ∧ Big (n+1) V ∧ Free n V ∧ V.n = n+8 := by
  obtain ⟨T,V,g,t,v,no⟩ := (openSlot hn).mp a
  have l := h T V g t v no
  have := t.2
  rw [g.price,bSize] at p
  have m : E (spike n) T := by
    by_contra bad
    have b : ¬ E (m0 n) T := noSmall (by rw [(markerSizes n).2.1]; omega)
    have := h V T (Inside.swap g) v t ⟨bad,b⟩
    omega
  have r := TrioNext.reverse m (by rw [(markerSizes n).1]; omega)
  exact ⟨V,⟨TrioNext.law.trans g.1 (MixOrder.vec (ProfileTrees.law.refl _) r
    (ProfileTrees.law.refl _)),TrioNext.law.trans
    (MixOrder.vec (ProfileTrees.law.refl _) m (ProfileTrees.law.refl _)) g.2⟩,v,no,by omega⟩

#print axioms openSlot
#print axioms squareFromDelay
#print axioms nextFromDelay
end TreeThree.AfterSpike
end
