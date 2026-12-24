import TreeThree.InsideLength
import TreeThree.SingleSideBridge

noncomputable section
namespace TreeThree.Inside
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (node project align tip tipIn chain bush up upIn upSize edge)
open GuardPair (fork forkSize)
open StarWarm (B J graft arms leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open MixOrder (Both)
open PairStart (Big row)
open MiddleSingle (Large)
open StrictSeeds (spike form)
open CombLevels (Word tree)
variable {n d : Nat} {T V W U X Y : Tree 1} {x y : Trio}

open TrioNext (Opt)
open StrictSeeds (pair)
open MiddleCut (Pairs)
variable {i j : Fin 4} {xs : List Trio}
open LeastUpper (Fixed)
variable {s : Nat}

theorem firstFixed (eq : n+1 = leaves-1) (w : MarkedCut.top (n+1) W)
    (fee : s+(n+4) = 3*(n+4)+2+W.n) (opt : Opt s (Fixed (n+1) W) xs) :
    ∃ x tail, xs = x::tail ∧ Both x ![W,spike n,spike n] := by
  have hk : 6 ≤ n+1 := by unfold leaves at eq; omega
  have max := SideSteps.pairRow hk w opt (r:=2) fee
  have u := MiddleCut.bTop hk
  cases xs with
  | nil =>
    obtain ⟨v,ys,h,_⟩ := first eq (TrioNext.ofMaximum max (xs:=[]) trivial (by simp) rfl)
    contradiction
  | cons x xs =>
    obtain ⟨T,V,g,t,v⟩ := opt.2.1 x (.head _)
    obtain ⟨ys,p,h,l,m⟩ := LeastUpper.fixedTransfer (t:=3*(n+4)+2+1) u opt.1.2.2
      (fun y i => opt.2.1 y (.tail _ i)) (by rw [bSize]; omega)
    have leg : Play (3*(n+4)+2) (row (n+1) T V :: ys) := by
      refine ⟨?_,?_,p⟩
      · have a := opt.1.1
        rw [g.price] at a
        rw [row,cost3,bSize]; omega
      intro q i e
      obtain ⟨z,a,C,D,r,c,d,rfl⟩ := m q i
      exact opt.1.2.1 z a (g.wrap r (ProfileTrees.law.refl _) ((MarkedCut.order u c d).mp e).2)
    have all : ∀ z ∈ row (n+1) T V :: ys, Pairs (n+1) z := by
      rw [LeastUpper.pairsEq hk]
      exact List.forall_mem_cons.mpr
        ⟨⟨T,V,⟨TrioNext.law.refl _,TrioNext.law.refl _⟩,t,v⟩,h⟩
    obtain ⟨z,zs,e,a,b⟩ := first eq (TrioNext.ofMaximum max leg all (by simp [l]))
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    have z := (StrictSeeds.valid (show 5 ≤ n by omega) 0).1
    exact ⟨x,xs,rfl,TrioNext.law.trans g.1
      (MixOrder.either (ProfileTrees.law.refl _) ((MarkedCut.order u z z).mp a).2),
      TrioNext.law.trans (MixOrder.either (ProfileTrees.law.refl _)
        ((MarkedCut.order u t v).mp b).2) g.2⟩

def eighth (n : Nat) (b : Bool) : Trio :=
  ![SingleSide.label (n+1) b 3,spike n,spike n]

theorem eighthSize (eq : n+1 = leaves-1) (b : Bool) :
    cost (eighth n b) = Trio.initial+7 := by
  rw [eighth,cost3,SingleSide.price _ _ _ (by decide),(markerSizes n).1]
  unfold Trio.initial leaves at *
  omega

theorem three (eq : n+1 = leaves-1)
    (opt : Opt Trio.initial TrioMore.Three (x::y::xs)) :
    ∃ b z u v g h q tail, xs = z::u::v::g::h::q::tail ∧
      Both g (UpperSteps.term (n+1) (SingleSide.label (n+1) (!b) 3)) ∧
      Both h (UpperSteps.term (n+1) (SingleSide.label (n+1) b 4)) ∧ Both q (eighth n b) := by
  obtain ⟨b,z,u,v,g,h,a,c,l,r,p,f,e,_,_,_,m,k,t,_⟩ := SingleSide.rows eq opt
  have hk : 6 ≤ n+1 := by unfold leaves at eq; omega
  have fee : Trio.initial+7+(n+4) = 3*(n+4)+2+(SingleSide.label (n+1) b 3).n := by
    rw [SingleSide.price _ _ _ (by decide)]
    unfold Trio.initial
    unfold leaves at eq
    omega
  obtain ⟨q,tail,rfl,a⟩ := firstFixed eq (SingleSide.classOf hk b).top fee t
  exact ⟨b,z,u,v,g,h,q,_,e,m,k,a⟩

#print axioms firstFixed
#print axioms eighthSize
#print axioms three
end TreeThree.Inside
end
