import TreeThree.AfterSpikeForced
import TreeThree.FanProject
import TreeThree.InsideFixed

/-! Replace the fixed component position by position. Both forced
pairs then transfer to the same first row of the optimal Three block. -/
noncomputable section
namespace TreeThree.AfterSpike
open TreeResearch
open ProfileTrees (E)
open StarWarm (B leaves)
open UnaryWarm (bSize cost3)
open QuadPhase (Trio cost)
open MixOrder (Both)
open PairStart (row)
open StrictSeeds (spike)
open Inside (m0 markerSizes eighth)
open TrioNext (Opt)
open LeastUpper (Fixed)
open MarkedCut (mid top)
open SingleSide (label)
open UpperSteps (term)
variable {n k s : Nat} {W T V : Tree 1} {x y : Trio} {xs : List Trio}

private theorem restore (hk : 6 ≤ k)
    (link : FanCut.Replace k W (B k) x y)
    (t : mid k T) (v : mid k V) (h : Both y (row k T V)) :
    Both x ![W,T,V] := by
  obtain ⟨U,R,g,u,r,rfl⟩ := link
  have b := MiddleCut.bTop hk
  exact ⟨TrioNext.law.trans g.1
      (MixOrder.either (ProfileTrees.law.refl _) ((MarkedCut.order b t v).mp h.1).2),
    TrioNext.law.trans (MixOrder.either (ProfileTrees.law.refl _)
      ((MarkedCut.order b u r).mp h.2).2) g.2⟩

theorem firstTwoFixed (eq : n+1 = leaves-1) (w : top (n+1) W)
    (fee : s+(n+4) = 3*(n+4)+2+W.n) (opt : Opt s (Fixed (n+1) W) xs) :
    ∃ x y tail, xs = x::y::tail ∧
      Both x ![W,spike n,spike n] ∧ Both y ![W,spike n,m0 n] := by
  have hn : 5 ≤ n := by unfold leaves at eq; omega
  have hk : 6 ≤ n+1 := by omega
  have mx := SideSteps.pairRow hk w opt (r:=2) fee
  obtain ⟨ys,p,h,l,_⟩ := FanCut.replaceRow (t:=3*(n+4)+2) (MiddleCut.bTop hk)
    opt.1 opt.2.1 (by rw [bSize]; omega)
  rw [←LeastUpper.pairsEq hk] at h
  obtain ⟨a,b,z,rfl,e,f⟩ := firstTwo eq (TrioNext.ofMaximum mx p h l.length_eq.symm)
  obtain ⟨u,v,_⟩ := InsideWarm.markers hn
  cases l with
  | cons left tail =>
    cases tail with
    | cons right _ =>
      exact ⟨_,_,_,rfl,restore hk left u.1 u.1 e,restore hk right u.1 v.1 f⟩

def ninth (n : Nat) (b : Bool) : Trio :=
  ![label (n+1) b 3,spike n,m0 n]

theorem ninthSize (eq : n+1 = leaves-1) (b : Bool) :
    cost (ninth n b) = Trio.initial+8 := by
  rw [ninth,cost3,SingleSide.price _ _ _ (by decide),(markerSizes n).1,(markerSizes n).2.1]
  unfold Trio.initial leaves at *
  omega

theorem four (eq : n+1 = leaves-1)
    (opt : Opt Trio.initial TrioMore.Three (x::y::xs)) :
    ∃ b z u v g h q r tail, xs = z::u::v::g::h::q::r::tail ∧
      Both g (term (n+1) (label (n+1) (!b) 3)) ∧
      Both h (term (n+1) (label (n+1) b 4)) ∧
      Both q (eighth n b) ∧ Both r (ninth n b) := by
  obtain ⟨b,z,u,v,g,h,a,c,l,w,p,f,e,_,_,_,m,k,t,_⟩ := SingleSide.rows eq opt
  have hk : 6 ≤ n+1 := by unfold leaves at eq; omega
  have fee : Trio.initial+7+(n+4) = 3*(n+4)+2+(label (n+1) b 3).n := by
    rw [SingleSide.price _ _ _ (by decide)]
    unfold Trio.initial
    unfold leaves at eq
    omega
  obtain ⟨q,r,tail,rfl,s,j⟩ := firstTwoFixed eq (SingleSide.classOf hk b).top fee t
  exact ⟨b,z,u,v,g,h,q,r,_,e,m,k,s,j⟩

#print axioms firstTwoFixed
#print axioms ninthSize
#print axioms four
end TreeThree.AfterSpike
end
