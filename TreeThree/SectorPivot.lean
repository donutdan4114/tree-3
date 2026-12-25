import TreeThree.SectorSplit

/-! A protected outside component and the exact exception to translation. -/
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

structure Pivot (n s : Nat) (P : Trio → Prop) (S : Tree 1 → Prop) (J : Trio → Prop)
    (A C : Tree 1) : Prop extends Sector n P S where
  a : Big (n+1) A
  c : Big (n+1) C
  outside : ¬ S A
  fit : A.n+C.n+(n+4) ≤ s
  upper : ∀ {x y}, J x → Match x y → P y → J y
  barrier : ∀ {x T V}, P x → J x → Both x (row (n+1) T V) →
    Big (n+1) T → Big (n+1) V → S V ∨ (E A V ∧ A.n < V.n)

theorem Pivot.low (b : Pivot n s P S J A C) (m : P x) (r : Reach n A x) : ¬ J x := by
  obtain ⟨_,_,g,t,v,e⟩ := r
  intro j
  rcases b.barrier m j (Inside.swap g) v t with h|h
  · exact b.outside (b.grow h e)
  exact (not_lt_of_ge (ProfileTrees.mono e)) h.2

theorem Pivot.steady (b : Pivot n s P S J A C) (m : P x) (g : Both x (row (n+1) T V))
    (t : Big (n+1) T) (v : Big (n+1) V) (miss : ¬ Match (row (n+1) A C) x)
    (p : ¬ Proper n A x) (u : E (guard n C) T) : ¬ Reach n A x ∧ ¬ J x := by
  have i : E (spike n) T := ProfileTrees.law.trans (left _ _) u
  have c : E C T := ProfileTrees.law.trans (right _ _) u
  have bad : ¬ E A V := fun e => miss (TrioNext.law.trans
    (MixOrder.either (ProfileTrees.law.refl _) (.inr ⟨e,c⟩)) g.2)
  have nv : ¬ E V A := by
    intro e
    have ne : ¬ V.n < A.n := fun l => p ⟨_,_,Inside.swap g,v,t,e,l⟩
    have := ProfileTrees.mono e
    exact bad (TrioNext.reverse e (by omega))
  have nt : ¬ E T A := fun e => b.outside (b.grow b.spike (ProfileTrees.law.trans i e))
  have hn := b.hn
  refine ⟨?_,fun j => (b.barrier m j g t v).elim (b.other m g t v i) (fun h => bad h.1)⟩
  rintro ⟨_,_,h,w,y,e⟩
  rcases PairStart.compare (by omega : 6 ≤ n+1) w y (TrioNext.law.trans g.2 h.1) with z|z
  · exact nt (ProfileTrees.law.trans z.1 e)
  exact nv (ProfileTrees.law.trans z.2 e)

#print axioms Pivot.low
#print axioms Pivot.steady
end TreeThree.AfterSpike
end
