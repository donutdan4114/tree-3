import TreeThree.SectorChoices
import TreeThree.SectorExtend
import TreeThree.SectorSeventh
import TreeThree.SectorSeeds

/-! Use the seventh supply also at the two preceding allowances. -/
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

theorem supplyAfterFive (eq : n+1 = leaves-1)
    (a : Big (n+1) A) (af : Free n A) (an : A.n = n+8)
    (C : Tree 1) (c : Big (n+1) C) (no : ¬ Markers n A C) (cn : C.n ≤ n+9) :
    Supply (3*(n+4)+7) (Five n A) (Within n (Extra (Markers n A) C)) := by
  have hn : 5 ≤ n := by unfold leaves at eq; omega
  have f : Free n C := ⟨fun h => no (.inl h),fun h => no (.inr (.inl h))⟩
  obtain ⟨V,v,vf,miss,e,l⟩ := sectorExtend eq a af an c f cn (fun h => no (.inr (.inr h)))
  have vn : V.n ≤ n+10 := by omega
  have seed : Within n (Larger n A V) (row (n+1) (spike n) V) :=
    ⟨_,_,⟨TrioNext.law.refl _,TrioNext.law.refl _⟩,spikeBig hn,v,
      .inl (.inl (ProfileTrees.law.refl _)),.inr (ProfileTrees.law.refl _)⟩
  have fee : cost (row (n+1) (spike n) V) ≤ 3*(n+4)+7 := by
    rw [row,cost3,bSize,spikeSize]; omega
  have rows := sevenSupply eq a af an v vf miss vn
  obtain ⟨ys,p,len,all⟩ := supplyPrepend rows (sixthAllowed hn v vf miss) seed fee
  refine ⟨ys,p,len,fun u i => ⟨(all u i).1,(all u i).2.weaken ?_⟩⟩
  intro W r
  rcases r with h|h
  · exact .inl h
  have := ProfileTrees.mono h
  exact .inr ⟨ProfileTrees.law.trans e h,by omega⟩

theorem supplyAfterFour (eq : n+1 = leaves-1)
    (a : Big (n+1) A) (af : Free n A) (an : A.n = n+8)
    (C : Tree 1) (c : Big (n+1) C) (no : ¬ Markers n A C) (cn : C.n ≤ n+9) :
    Supply (3*(n+4)+6) (Four n A) (Within n (Extra (Markers n A) C)) := by
  have hn : 5 ≤ n := by unfold leaves at eq; omega
  refine supplyPrepend (supplyAfterFive eq a af an C c no cn)
    (fifthAllowed hn a af) ?_ ?_
  · exact ⟨_,_,⟨TrioNext.law.refl _,TrioNext.law.refl _⟩,(InsideWarm.markers hn).2.1,a,
      .inl (.inr (.inl (ProfileTrees.law.refl _))),.inl (.inr (.inr (ProfileTrees.law.refl _)))⟩
  rw [row,cost3,bSize,(markerSizes n).2.1]
  omega

theorem earlyChoice (eq : n+1 = leaves-1)
    (a : Big (n+1) A) (an : A.n = n+8) (fee : t ≤ 3*(n+4)+7)
    (b : Sector n P (Markers n A)) (down : DownGame n P)
    (supply : ∀ C, Big (n+1) C → ¬ Markers n A C → C.n ≤ n+9 →
      Supply t P (Within n (Extra (Markers n A) C)))
    (o : Opt t P xs) : reserve ≤ xs.length ∧
      ∀ u tail, xs=u::tail → OutsideLarge n A u := by
  have hn := b.hn
  constructor
  · obtain ⟨w,f,m⟩ := InsideWarm.markers hn
    have l := (markerSizes n).2.2.1
    have no : ¬ Markers n A (m1 n) := by
      obtain ⟨_,s,z⟩ := InsideWarm.exclusions hn
      exact fun h => h.elim s (fun h => h.elim z (noSmall (by omega)))
    obtain ⟨ws,p,len,all⟩ := supply _ m no (by omega)
    exact len.trans (o.2.2 _ p (fun u i => (all u i).1))
  rintro u tail rfl T V g p v no
  by_contra! small
  have k := b.delay eq down (markersCheap hn a an) supply o v no (by omega)
  have l := (k [] u tail rfl ⟨_,_,Inside.swap g,v,p,ProfileTrees.law.refl _⟩).1
  have := reserveSize eq
  rw [List.length_nil] at l
  omega

#print axioms supplyAfterFive
#print axioms supplyAfterFour
#print axioms earlyChoice
end TreeThree.AfterSpike
end
