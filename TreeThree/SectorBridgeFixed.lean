import TreeThree.SectorMain
import TreeThree.DelayBridge

/-! Seven strict pairs at the first pair input. A common free arm occurs
in the fourth and fifth pairs, then the sixth must use an arm missing it.
The seventh uses two copies of the fourth partner. -/
noncomputable section
namespace TreeThree.AfterSpike
open TreeResearch
open ProfileTrees (E)
open StarWarm (B leaves)
open UnaryWarm (bSize cost3)
open QuadPhase (Trio cost)
open MixOrder (Both)
open PairStart (Big row)
open StrictSeeds (spike)
open Inside (m0 markerSizes eighth)
open TrioNext (Opt)
open LeastUpper (Fixed)
open MarkedCut (mid top)
open SingleSide (label)
open UpperSteps (term)
variable {n k s : Nat} {W T V : Tree 1} {x y : Trio} {xs : List Trio}

private theorem restoreSector (hk : 6 ≤ k)
    (link : FanCut.Replace k W (B k) x y)
    (t : mid k T) (v : mid k V) (h : Both y (row k T V)) :
    Both x ![W,T,V] := by
  obtain ⟨U,R,g,u,r,rfl⟩ := link
  have b := MiddleCut.bTop hk
  exact ⟨TrioNext.law.trans g.1
      (MixOrder.either (ProfileTrees.law.refl _) ((MarkedCut.order b t v).mp h.1).2),
    TrioNext.law.trans (MixOrder.either (ProfileTrees.law.refl _)
      ((MarkedCut.order b u r).mp h.2).2) g.2⟩

def twelfth (n : Nat) (b : Bool) (A : Tree 1) : Trio :=
  ![label (n+1) b 3,m0 n,A]

def thirteenth (n : Nat) (b : Bool) (T : Tree 1) : Trio :=
  ![label (n+1) b 3,spike n,T]

theorem twelfthSize (eq : n+1 = leaves-1) (b : Bool) (a : V.n = n+8) :
    cost (twelfth n b V) = Trio.initial+11 := by
  rw [twelfth,cost3,SingleSide.price _ _ _ (by decide),(markerSizes n).2.1,a]
  unfold Trio.initial leaves at *
  omega

theorem thirteenthSize (eq : n+1 = leaves-1) (b : Bool) (t : T.n = n+10) :
    cost (thirteenth n b T) = Trio.initial+12 := by
  rw [thirteenth,cost3,SingleSide.price _ _ _ (by decide),spikeSize,t]
  unfold Trio.initial leaves at *
  omega

def fourteenth (n : Nat) (b : Bool) (A : Tree 1) : Trio :=
  ![label (n+1) b 3,A,A]

theorem fourteenthSize (eq : n+1 = leaves-1) (b : Bool) (a : V.n = n+8) :
    cost (fourteenth n b V) = Trio.initial+13 := by
  rw [fourteenth,cost3,SingleSide.price _ _ _ (by decide),a]
  unfold Trio.initial leaves at *
  omega

theorem firstSevenFixed (eq : n+1 = leaves-1) (w : top (n+1) W)
    (fee : s+(n+4) = 3*(n+4)+2+W.n) (opt : Opt s (Fixed (n+1) W) xs) :
    ∃ p q r u v z j tail A T, xs = p::q::r::u::v::z::j::tail ∧
      Both p ![W,spike n,spike n] ∧ Both q ![W,spike n,m0 n] ∧
      Both r ![W,m0 n,m0 n] ∧ Both u ![W,spike n,A] ∧
      Both v ![W,m0 n,A] ∧ Both z ![W,spike n,T] ∧ Both j ![W,A,A] ∧
      Big (n+1) A ∧ Free n A ∧ A.n = n+8 ∧
      Big (n+1) T ∧ Free n T ∧ ¬ E A T ∧ T.n = n+10 := by
  have hn : 5 ≤ n := by unfold leaves at eq; omega
  have hk : 6 ≤ n+1 := by omega
  have mx := SideSteps.pairRow hk w opt (r:=2) fee
  obtain ⟨ys,p,h,l,_⟩ := FanCut.replaceRow (t:=3*(n+4)+2) (MiddleCut.bTop hk)
    opt.1 opt.2.1 (by rw [bSize]; omega)
  rw [←LeastUpper.pairsEq hk] at h
  obtain ⟨_,_,_,_,_,_,_,_,A,T,rfl,e₁,e₂,e₃,e₄,e₅,e₆,e₇,a,af,an,t,tf,miss,tn⟩ :=
    sevenStart eq (TrioNext.ofMaximum mx p h l.length_eq.symm)
  obtain ⟨u,v,_⟩ := InsideWarm.markers hn
  obtain ⟨_,_,r₁,l1,rfl⟩ := List.forall₂_cons_right_iff.mp l
  obtain ⟨_,_,r₂,l2,rfl⟩ := List.forall₂_cons_right_iff.mp l1
  obtain ⟨_,_,r₃,l3,rfl⟩ := List.forall₂_cons_right_iff.mp l2
  obtain ⟨_,_,r₄,l4,rfl⟩ := List.forall₂_cons_right_iff.mp l3
  obtain ⟨_,_,r₅,l5,rfl⟩ := List.forall₂_cons_right_iff.mp l4
  obtain ⟨_,_,r₆,l6,rfl⟩ := List.forall₂_cons_right_iff.mp l5
  obtain ⟨_,_,r₇,_,rfl⟩ := List.forall₂_cons_right_iff.mp l6
  exact ⟨_,_,_,_,_,_,_,_,A,T,rfl,
    restoreSector hk r₁ u.1 u.1 e₁,restoreSector hk r₂ u.1 v.1 e₂,
    restoreSector hk r₃ v.1 v.1 e₃,restoreSector hk r₄ u.1 a.1 e₄,
    restoreSector hk r₅ v.1 a.1 e₅,restoreSector hk r₆ u.1 t.1 e₆,
    restoreSector hk r₇ a.1 a.1 e₇,a,af,an,t,tf,miss,tn⟩

theorem sectorNine (eq : n+1 = leaves-1)
    (opt : Opt Trio.initial TrioMore.Three (x::y::xs)) :
    ∃ b z u v g h q r a c i j k tail A T, xs = z::u::v::g::h::q::r::a::c::i::j::k::tail ∧
      Both g (term (n+1) (label (n+1) (!b) 3)) ∧
      Both h (term (n+1) (label (n+1) b 4)) ∧
      Both q (eighth n b) ∧ Both r (ninth n b) ∧
      Both a (tenth n b) ∧ Both c (eleventh n b A) ∧
      Both i (twelfth n b A) ∧ Both j (thirteenth n b T) ∧ Both k (fourteenth n b A) ∧
      Big (n+1) A ∧ Free n A ∧ A.n = n+8 ∧
      Big (n+1) T ∧ Free n T ∧ ¬ E A T ∧ T.n = n+10 := by
  obtain ⟨b,z,u,v,g,h,a,c,l,w,p,f,e,_,_,_,m,k,t,_⟩ := SingleSide.rows eq opt
  have hk : 6 ≤ n+1 := by unfold leaves at eq; omega
  have fee : Trio.initial+7+(n+4) = 3*(n+4)+2+(label (n+1) b 3).n := by
    rw [SingleSide.price _ _ _ (by decide)]
    unfold Trio.initial
    unfold leaves at eq
    omega
  obtain ⟨q,r,i,j,o,d,mv,tail,A,T,rfl,y₁,y₂,y₃,y₄,y₅,y₆,y₇,arms⟩ :=
    firstSevenFixed eq (SingleSide.classOf hk b).top fee t
  exact ⟨b,z,u,v,g,h,q,r,i,j,o,d,mv,_,A,T,e,m,k,y₁,y₂,y₃,y₄,y₅,y₆,y₇,arms⟩

#print axioms twelfthSize
#print axioms thirteenthSize
#print axioms fourteenthSize
#print axioms firstSevenFixed
#print axioms sectorNine
end TreeThree.AfterSpike
end
