import TreeThree.SectorPhase
import TreeThree.SectorDomain

/-! Small witnesses, the fifth and sixth allowances, and prepending a newly forbidden pair. -/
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
variable {R : Tree 1 → Prop}
open MiddleSingle (Large)

theorem markersCheap (hn : 5 ≤ n) (a : Big (n+1) A) (an : A.n = n+8) :
    CheapArm n (Markers n A) := by
  rintro V _ (s|m|e)
  · exact ⟨_,spikeBig hn,.inl (ProfileTrees.law.refl _),by rw [spikeSize]; omega,s⟩
  · exact ⟨_,(InsideWarm.markers hn).2.1,.inr (.inl (ProfileTrees.law.refl _)),
      by rw [(markerSizes n).2.1]; omega,m⟩
  exact ⟨_,a,.inr (.inr (ProfileTrees.law.refl _)),by omega,e⟩

theorem largerCheap (hn : 5 ≤ n) (a : Big (n+1) A) (an : A.n = n+8)
    (t : Big (n+1) T) (tn : T.n = n+10) : CheapArm n (Larger n A T) := by
  rintro V v (m|e)
  · obtain ⟨W,w,h,p,f⟩ := markersCheap hn a an v m
    exact ⟨W,w,.inl h,p,f⟩
  exact ⟨_,t,.inr (ProfileTrees.law.refl _),tn.le,e⟩

theorem Within.weaken {U : Tree 1 → Prop} (w : Within n S x) (f : ∀ V, S V → U V) :
    Within n U x := by
  obtain ⟨_,_,g,t,v,l,r⟩ := w
  exact ⟨_,_,g,t,v,f _ l,f _ r⟩

theorem supplyPrepend {L : Trio → Prop} {C D : Tree 1}
    (supply : Supply (s+1) (fun y => P y ∧ Ban n C D y) L)
    (m : P (row (n+1) C D)) (r : L (row (n+1) C D)) (p : cost (row (n+1) C D) ≤ s) :
    Supply s P L := by
  obtain ⟨xs,play,len,k⟩ := supply
  exact ⟨_::xs,⟨p,fun y i => (k y i).1.2,play⟩,by rw [List.length_cons]; omega,
    List.forall_mem_cons.mpr ⟨⟨m,r⟩,fun y i => ⟨(k y i).1.1,(k y i).2⟩⟩⟩

theorem fifthAllowed (hn : 5 ≤ n) (a : Big (n+1) A) (af : Free n A) :
    Four n A (row (n+1) (m0 n) A) := by
  have m := (InsideWarm.markers hn).2.1
  refine ⟨(openSlot hn).mpr ⟨_,_,⟨TrioNext.law.refl _,TrioNext.law.refl _⟩,m,a,af⟩,?_⟩
  intro e
  exact (PairStart.compare (by omega : 6 ≤ n+1) m a e).elim
    (fun h => (InsideWarm.exclusions hn).1 h.1) (fun h => af.1 h.1)

theorem sixthAllowed (hn : 5 ≤ n) (t : Big (n+1) T) (tf : Free n T) (miss : ¬ E A T) :
    Five n A (row (n+1) (spike n) T) := by
  have h : ¬ Markers n A T := fun h => h.elim tf.1 (fun h => h.elim tf.2 miss)
  have g : Both (row (n+1) (spike n) T) (row (n+1) (spike n) T) :=
    ⟨TrioNext.law.refl _,TrioNext.law.refl _⟩
  exact downFive ((sectorFive hn).free t (spikeBig hn) h)
    (PairStart.ok (by omega) (spikeBig hn) t) (Inside.swap g).1

#print axioms markersCheap
#print axioms largerCheap
#print axioms Within.weaken
#print axioms supplyPrepend
#print axioms fifthAllowed
#print axioms sixthAllowed
end TreeThree.AfterSpike
end
