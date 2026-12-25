import TreeThree.DelayMain
import TreeThree.AfterSpikeBridge

/-! The first four strict pairs in the row at pair input two.
The fourth pair retains one unspecified arm with both marker exclusions. -/
noncomputable section
namespace TreeThree.AfterSpike
open TreeResearch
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

private theorem restorePair (hk : 6 ≤ k)
    (link : FanCut.Replace k W (B k) x y)
    (t : mid k T) (v : mid k V) (h : Both y (row k T V)) :
    Both x ![W,T,V] := by
  obtain ⟨U,R,g,u,r,rfl⟩ := link
  have b := MiddleCut.bTop hk
  exact ⟨TrioNext.law.trans g.1
      (MixOrder.either (ProfileTrees.law.refl _) ((MarkedCut.order b t v).mp h.1).2),
    TrioNext.law.trans (MixOrder.either (ProfileTrees.law.refl _)
      ((MarkedCut.order b u r).mp h.2).2) g.2⟩

def tenth (n : Nat) (b : Bool) : Trio :=
  ![label (n+1) b 3,m0 n,m0 n]

def eleventh (n : Nat) (b : Bool) (V : Tree 1) : Trio :=
  ![label (n+1) b 3,spike n,V]

theorem tenthSize (eq : n+1 = leaves-1) (b : Bool) :
    cost (tenth n b) = Trio.initial+9 := by
  rw [tenth,cost3,SingleSide.price _ _ _ (by decide),(markerSizes n).2.1]
  unfold Trio.initial leaves at *
  omega

theorem eleventhSize (eq : n+1 = leaves-1) (b : Bool) (v : V.n = n+8) :
    cost (eleventh n b V) = Trio.initial+10 := by
  rw [eleventh,cost3,SingleSide.price _ _ _ (by decide),spikeSize,v]
  unfold Trio.initial leaves at *
  omega

theorem firstFour (eq : n+1 = leaves-1)
    (opt : Opt (3*(n+4)+2) (MiddleCut.Pairs (n+1)) xs) :
    ∃ p q r u tail V, xs = p::q::r::u::tail ∧
      Both p (StrictSeeds.pair n 0 0) ∧ Both q (winner n) ∧ Both r (square n) ∧
      Both u (row (n+1) (spike n) V) ∧ Big (n+1) V ∧ Free n V ∧ V.n = n+8 := by
  obtain ⟨pre,tail,rfl,l,_⟩ := PairStart.split eq le_rfl opt
  cases pre with
  | nil => exact (Inside.nonempty eq l rfl).elim
  | cons p ps =>
    have a := Inside.after eq l
    cases ps with
    | nil => exact (nonempty eq a rfl).elim
    | cons q qs =>
      obtain ⟨r,u,rest,rfl,g,⟨V,h,t,f,z⟩,_⟩ := delayStart eq (after eq a)
      exact ⟨p,q,r,u,rest++tail,V,rfl,Inside.strictFirst eq l,forced eq a,g,h,t,f,z⟩

theorem firstFourFixed (eq : n+1 = leaves-1) (w : top (n+1) W)
    (fee : s+(n+4) = 3*(n+4)+2+W.n) (opt : Opt s (Fixed (n+1) W) xs) :
    ∃ p q r u tail V, xs = p::q::r::u::tail ∧
      Both p ![W,spike n,spike n] ∧ Both q ![W,spike n,m0 n] ∧
      Both r ![W,m0 n,m0 n] ∧ Both u ![W,spike n,V] ∧
      Big (n+1) V ∧ Free n V ∧ V.n = n+8 := by
  have hn : 5 ≤ n := by unfold leaves at eq; omega
  have hk : 6 ≤ n+1 := by omega
  have mx := SideSteps.pairRow hk w opt (r:=2) fee
  obtain ⟨ys,p,h,l,_⟩ := FanCut.replaceRow (t:=3*(n+4)+2) (MiddleCut.bTop hk)
    opt.1 opt.2.1 (by rw [bSize]; omega)
  rw [←LeastUpper.pairsEq hk] at h
  obtain ⟨a,b,c,d,z,V,rfl,e,f,g,j,t,o,q⟩ :=
    firstFour eq (TrioNext.ofMaximum mx p h l.length_eq.symm)
  obtain ⟨u,v,_⟩ := InsideWarm.markers hn
  cases l with
  | cons one l =>
    cases l with
    | cons two l =>
      cases l with
      | cons three l =>
        cases l with
        | cons four _ =>
          exact ⟨_,_,_,_,_,V,rfl,restorePair hk one u.1 u.1 e,restorePair hk two u.1 v.1 f,
            restorePair hk three v.1 v.1 g,restorePair hk four u.1 t.1 j,t,o,q⟩

theorem six (eq : n+1 = leaves-1)
    (opt : Opt Trio.initial TrioMore.Three (x::y::xs)) :
    ∃ b z u v g h q r a c tail V, xs = z::u::v::g::h::q::r::a::c::tail ∧
      Both g (term (n+1) (label (n+1) (!b) 3)) ∧
      Both h (term (n+1) (label (n+1) b 4)) ∧
      Both q (eighth n b) ∧ Both r (ninth n b) ∧
      Both a (tenth n b) ∧ Both c (eleventh n b V) ∧
      Big (n+1) V ∧ Free n V ∧ V.n = n+8 := by
  obtain ⟨b,z,u,v,g,h,a,c,l,w,p,f,e,_,_,_,m,k,t,_⟩ := SingleSide.rows eq opt
  have hk : 6 ≤ n+1 := by unfold leaves at eq; omega
  have fee : Trio.initial+7+(n+4) = 3*(n+4)+2+(label (n+1) b 3).n := by
    rw [SingleSide.price _ _ _ (by decide)]
    unfold Trio.initial
    unfold leaves at eq
    omega
  obtain ⟨q,r,i,j,tail,V,rfl,y₁,y₂,y₃,y₄,v₁,v₂,v₃⟩ :=
    firstFourFixed eq (SingleSide.classOf hk b).top fee t
  exact ⟨b,z,u,v,g,h,q,r,i,j,_,V,e,m,k,y₁,y₂,y₃,y₄,v₁,v₂,v₃⟩

#print axioms tenthSize
#print axioms eleventhSize
#print axioms firstFour
#print axioms firstFourFixed
#print axioms six
end TreeThree.AfterSpike
end
