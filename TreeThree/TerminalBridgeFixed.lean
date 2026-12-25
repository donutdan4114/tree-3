import TreeThree.TerminalBridgeMain
import TreeThree.SectorBridge

/-! Restore the common fixed upper and side flag, including the
one-vertex extension of the thirteenth partner at position fifteen. -/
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

private theorem restoreTerminal (hk : 6 ≤ k)
    (link : FanCut.Replace k W (B k) x y)
    (t : mid k T) (v : mid k V) (h : Both y (row k T V)) :
    Both x ![W,T,V] := by
  obtain ⟨U,R,g,u,r,rfl⟩ := link
  have b := MiddleCut.bTop hk
  exact ⟨TrioNext.law.trans g.1
      (MixOrder.either (ProfileTrees.law.refl _) ((MarkedCut.order b t v).mp h.1).2),
    TrioNext.law.trans (MixOrder.either (ProfileTrees.law.refl _)
      ((MarkedCut.order b u r).mp h.2).2) g.2⟩

def fifteenth (n : Nat) (b : Bool) (W : Tree 1) : Trio :=
  ![label (n+1) b 3,m0 n,W]

theorem fifteenthSize (eq : n+1 = leaves-1) (b : Bool) (a : V.n = n+11) :
    cost (fifteenth n b V) = Trio.initial+14 := by
  rw [fifteenth,cost3,SingleSide.price _ _ _ (by decide),(markerSizes n).2.1,a]
  unfold Trio.initial leaves at *
  omega

theorem firstEightFixed (eq : n+1 = leaves-1) (w : top (n+1) W)
    (fee : s+(n+4) = 3*(n+4)+2+W.n) (opt : Opt s (Fixed (n+1) W) xs) :
    ∃ p q r u v z j i tail A T L, xs = p::q::r::u::v::z::j::i::tail ∧
      Both p ![W,spike n,spike n] ∧ Both q ![W,spike n,m0 n] ∧
      Both r ![W,m0 n,m0 n] ∧ Both u ![W,spike n,A] ∧
      Both v ![W,m0 n,A] ∧ Both z ![W,spike n,T] ∧ Both j ![W,A,A] ∧
      Both i ![W,m0 n,L] ∧
      Big (n+1) A ∧ Free n A ∧ A.n = n+8 ∧
      Big (n+1) T ∧ Free n T ∧ ¬ E A T ∧ T.n = n+10 ∧ Cover n A T L := by
  have hn : 5 ≤ n := by unfold leaves at eq; omega
  have hk : 6 ≤ n+1 := by omega
  have mx := SideSteps.pairRow hk w opt (r:=2) fee
  obtain ⟨ys,p,h,l,_⟩ := FanCut.replaceRow (t:=3*(n+4)+2) (MiddleCut.bTop hk)
    opt.1 opt.2.1 (by rw [bSize]; omega)
  rw [←LeastUpper.pairsEq hk] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,A,T,L,rfl,e₁,e₂,e₃,e₄,e₅,e₆,e₇,e₈,a,af,an,t,tf,miss,tn,cov⟩ :=
    eightStart eq (TrioNext.ofMaximum mx p h l.length_eq.symm)
  obtain ⟨u,v,_⟩ := InsideWarm.markers hn
  obtain ⟨_,_,r₁,l1,rfl⟩ := List.forall₂_cons_right_iff.mp l
  obtain ⟨_,_,r₂,l2,rfl⟩ := List.forall₂_cons_right_iff.mp l1
  obtain ⟨_,_,r₃,l3,rfl⟩ := List.forall₂_cons_right_iff.mp l2
  obtain ⟨_,_,r₄,l4,rfl⟩ := List.forall₂_cons_right_iff.mp l3
  obtain ⟨_,_,r₅,l5,rfl⟩ := List.forall₂_cons_right_iff.mp l4
  obtain ⟨_,_,r₆,l6,rfl⟩ := List.forall₂_cons_right_iff.mp l5
  obtain ⟨_,_,r₇,l7,rfl⟩ := List.forall₂_cons_right_iff.mp l6
  obtain ⟨_,_,r₈,_,rfl⟩ := List.forall₂_cons_right_iff.mp l7
  exact ⟨_,_,_,_,_,_,_,_,_,A,T,L,rfl,
    restoreTerminal hk r₁ u.1 u.1 e₁,restoreTerminal hk r₂ u.1 v.1 e₂,
    restoreTerminal hk r₃ v.1 v.1 e₃,restoreTerminal hk r₄ u.1 a.1 e₄,
    restoreTerminal hk r₅ v.1 a.1 e₅,restoreTerminal hk r₆ u.1 t.1 e₆,
    restoreTerminal hk r₇ a.1 a.1 e₇,
    restoreTerminal hk r₈ v.1 cov.1.1 e₈,a,af,an,t,tf,miss,tn,cov⟩

theorem terminalTen (eq : n+1 = leaves-1)
    (opt : Opt Trio.initial TrioMore.Three (x::y::xs)) :
    ∃ b z u v g h q r a c i j k l tail A T L, xs = z::u::v::g::h::q::r::a::c::i::j::k::l::tail ∧
      Both g (term (n+1) (label (n+1) (!b) 3)) ∧
      Both h (term (n+1) (label (n+1) b 4)) ∧
      Both q (eighth n b) ∧ Both r (ninth n b) ∧
      Both a (tenth n b) ∧ Both c (eleventh n b A) ∧
      Both i (twelfth n b A) ∧ Both j (thirteenth n b T) ∧ Both k (fourteenth n b A) ∧
      Both l (fifteenth n b L) ∧
      Big (n+1) A ∧ Free n A ∧ A.n = n+8 ∧
      Big (n+1) T ∧ Free n T ∧ ¬ E A T ∧ T.n = n+10 ∧ Cover n A T L := by
  obtain ⟨b,z,u,v,g,h,a,c,l,w,p,f,e,_,_,_,m,k,t,_⟩ := SingleSide.rows eq opt
  have hk : 6 ≤ n+1 := by unfold leaves at eq; omega
  have fee : Trio.initial+7+(n+4) = 3*(n+4)+2+(label (n+1) b 3).n := by
    rw [SingleSide.price _ _ _ (by decide)]
    unfold Trio.initial
    unfold leaves at eq
    omega
  obtain ⟨q,r,i,j,o,d,mv,ll,tail,A,T,L,rfl,y₁,y₂,y₃,y₄,y₅,y₆,y₇,y₈,arms⟩ :=
    firstEightFixed eq (SingleSide.classOf hk b).top fee t
  exact ⟨b,z,u,v,g,h,q,r,i,j,o,d,mv,ll,_,A,T,L,e,m,k,y₁,y₂,y₃,y₄,y₅,y₆,y₇,y₈,arms⟩

#print axioms fifteenthSize
#print axioms firstEightFixed
#print axioms terminalTen
end TreeThree.AfterSpike
end
