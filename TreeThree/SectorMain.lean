import TreeThree.SectorOpen

/-! The first seven pairs, including the first pair in the upper region. -/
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

theorem upperStart (eq : n+1 = leaves-1)
    (a : Big (n+1) A) (af : Free n A) (an : A.n = n+8)
    (t : Big (n+1) T) (tf : Free n T) (miss : ¬ E A T) (tn : T.n = n+10)
    (o : Opt (3*(n+4)+8) (Six n A T) xs) :
    ∃ z tail, xs=z::tail ∧ Both z (row (n+1) A A) := by
  obtain ⟨pre,tail,rfl,u,_⟩ := whole eq a af an t tf miss tn o
  obtain ⟨ws,p,l,h⟩ := sevenSupply eq a af an t tf miss tn.le
  have len := l.trans (u.2.2 _ p h)
  cases pre with
  | nil =>
    have := reserveSize eq
    rw [List.length_nil] at len
    omega
  | cons x rest => exact ⟨x,rest++tail,rfl,seventh eq a af an t tf miss tn u⟩

theorem sevenStart (eq : n+1 = leaves-1)
    (opt : Opt (3*(n+4)+2) (MiddleCut.Pairs (n+1)) xs) :
    ∃ p q r u v w z tail A T, xs=p::q::r::u::v::w::z::tail ∧
      Both p (StrictSeeds.pair n 0 0) ∧ Both q (winner n) ∧ Both r (square n) ∧
      Both u (row (n+1) (spike n) A) ∧ Both v (row (n+1) (m0 n) A) ∧
      Both w (row (n+1) (spike n) T) ∧ Both z (row (n+1) A A) ∧
      Big (n+1) A ∧ Free n A ∧ A.n=n+8 ∧
      Big (n+1) T ∧ Free n T ∧ ¬ E A T ∧ T.n=n+10 := by
  obtain ⟨pre,tail,rfl,l,_⟩ := PairStart.split eq le_rfl opt
  cases pre with
  | nil => exact (Inside.nonempty eq l rfl).elim
  | cons p ps =>
    have j := Inside.after eq l
    cases ps with
    | nil => exact (nonempty eq j rfl).elim
    | cons q qs =>
      obtain ⟨r,u,rest,rfl,g,⟨A,h,a,af,an⟩,o⟩ := delayStart eq (after eq j)
      obtain ⟨v,w,more,T,rfl,i,k,t,tf,miss,tn,s⟩ := fifthAndSixth eq a af an (banSuffix o h)
      obtain ⟨z,last,rfl,y⟩ := upperStart eq a af an t tf miss tn s
      exact ⟨p,q,r,u,v,w,z,last++tail,A,T,rfl,Inside.strictFirst eq l,forced eq j,g,h,i,k,y,
        a,af,an,t,tf,miss,tn⟩

#print axioms upperStart
#print axioms sevenStart
end TreeThree.AfterSpike
end
