import TreeThree.SectorCost

/-! Keep the small witnesses on both sides while decreasing pair prices. -/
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

def UpwardArm (R : Tree 1 → Prop) := ∀ {T V}, R T → E T V → R V

def CheapArm (n : Nat) (R : Tree 1 → Prop) :=
  ∀ {T}, Big (n+1) T → R T → ∃ U, Big (n+1) U ∧ R U ∧ U.n ≤ n+10 ∧ E U T

def DownGame (n : Nat) (P : Trio → Prop) :=
  ∀ {x y}, P y → Large (n+1) x → Match x y → P x

theorem Within.arms (hn : 5 ≤ n) (up : UpwardArm R) (a : Within n R x)
    (g : Match x (row (n+1) T V)) (t : Big (n+1) T) (v : Big (n+1) V) : R T ∧ R V := by
  obtain ⟨_,_,h,_,_,l,r⟩ := a
  rcases PairStart.compare (by omega : 6 ≤ n+1) t v (TrioNext.law.trans h.2 g) with p|p
  · exact ⟨up l p.1,up r p.2⟩
  exact ⟨up r p.2,up l p.1⟩

theorem Within.lift (hn : 5 ≤ n) (up : UpwardArm R) (a : Within n R x)
    (e : Match x y) (m : Remaining n y) : Within n R y := by
  obtain ⟨T,V,g,t,v,_⟩ := (classify hn).mp m
  exact ⟨_,_,g,t,v,a.arms hn up (TrioNext.law.trans e g.1) t v⟩

theorem Sector.shrink (sector : Sector n P S) (down : DownGame n P)
    (up : UpwardArm R) (cheap : CheapArm n R) : Shrink n P (Within n R) := by
  intro x s m h lo gt
  have hn := sector.hn
  have hk : 6 ≤ n+1 := by omega
  obtain ⟨T,V,g,t,v,l,r⟩ := h
  obtain ⟨T',t',l',p,e⟩ := cheap t l
  obtain ⟨V',v',r',q,f⟩ := cheap v r
  let y := row (n+1) T' V'
  have b := PairStart.ok hk t' v'
  have h' : Within n R y :=
    ⟨_,_,⟨TrioNext.law.refl _,TrioNext.law.refl _⟩,t',v',l',r'⟩
  have hit : Match y x :=
    TrioNext.law.trans (MixOrder.vec (ProfileTrees.law.refl _) e f) g.2
  have price : cost y ≤ 4*(n+8) := by unfold y; rw [row,cost3,bSize]; omega
  have top := (sector.base m).1.1
  obtain ⟨z,zs,play,_,len,all⟩ := MarkedTrim.chain (MiddleCut.productThree hk top.1.1)
    (MiddleCut.productThree hk b.1.1) hit (price.trans lo) gt.le
  unfold y at price
  refine ⟨z::zs,play,by omega,?_⟩
  intro u k
  obtain ⟨_,i,j,_⟩ := all u k
  have pairs : MiddleCut.Pairs (n+1) u :=
    ⟨MiddleCut.between hk b.1.1 top.1.1 i j,fun d => top.1.2 (d.map j)⟩
  have live := down m ⟨pairs,b.2.map i⟩ j
  exact ⟨live,h'.lift hn up i (sector.base live),j⟩

#print axioms Within.arms
#print axioms Within.lift
#print axioms Sector.shrink
end TreeThree.AfterSpike
end
