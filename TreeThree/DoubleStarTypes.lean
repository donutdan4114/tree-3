import TreeThree.DoubleStarSafe
import TreeThree.UpperStar

/-! The three hypothetical initial moves force every marked upper
arm in their residual to be a pure star. -/
noncomputable section
namespace TreeThree.DoubleStar
open TreeResearch
open ProfileTrees (E)
open RayShape (bush up upIn upSize extend)
open StarWarm (A B J high fitsA more leaves)
open GuardPair (fork left forkSize)
open UnaryWarm (aSize bSize jSize cost3)
open QuadPhase (Trio Match cost Play)
open TrioMore (Three)
open StarSpare (High)
open StarTypes (Two low)
open MixOrder (Both)
open JointPack (Marked)
open ChoiceArm (χ fits)
variable {k n m i s t : Nat} {b c : Bool} {T U V W T' U' V' W' : Tree 1}
  {x y z p q : Trio} {xs ys pre : List Trio}

def Live (k : Nat) (x : Trio) :=
  ¬ Match ![B k,B k,A k] x ∧ ¬ Match ![J k,J k,J k] x ∧ ¬ Match ![up (B k),J k,J k] x

theorem chooseStar (hk : 6 ≤ k) (g : Live k x) (mark : Marked k x) :
    ∃ n T V, Star k x n T V := by
  obtain ⟨a,b,c⟩ := g
  have some : ∃ i, E (B k) (x i) := by
    by_contra! m
    exact b (StarSpare.send (fun i => (mark i).resolve_left (m i))
      ((mark 0).resolve_left (m 0)))
  obtain ⟨i,h⟩ := some
  obtain ⟨T,V,l,t,v,j,y⟩ := JointPack.only (allHigh mark) mark a h
  have s : ¬ E (J k) (x i) := fun u => b (TrioNext.law.trans (MixOrder.vec u j y) l.2)
  have r : ¬ E (up (B k)) (x i) := fun u => c (TrioNext.law.trans (MixOrder.vec u j y) l.2)
  obtain ⟨n,left,right⟩ := UpperStar.star hk h s r
  have rt := ProfileTrees.law.refl T
  have rv := ProfileTrees.law.refl V
  exact ⟨n,T,V,⟨TrioNext.law.trans l.1 (MixOrder.vec left rt rv),
    TrioNext.law.trans (MixOrder.vec right rt rv) l.2⟩,t,v,j,y⟩

theorem chooseTwo (hk : 6 ≤ k) (g : Live k x) (mark : Marked k x) :
    ∃ p q, Image k x p ∧ Image k x q ∧ cost p ≤ cost x+2 ∧ cost q ≤ cost x+2 ∧ ¬ Match p q := by
  obtain ⟨_,_,_,h⟩ := chooseStar hk g mark
  exact ⟨_,_,.star false h,.star true h,h.small false,h.small true,h.double⟩

theorem chooseOne (hk : 6 ≤ k) (g : Live k x) : ∃ p, Image k x p := by
  by_cases all : High (A k) x
  swap
  · unfold High at all
    push_neg at all
    obtain ⟨i,h⟩ := all
    obtain ⟨U,V,w⟩ := MixOrder.orient x i
    exact ⟨_,.low w h⟩
  by_cases ok : Marked k x
  · obtain ⟨_,_,_,h⟩ := chooseStar hk g ok
    exact ⟨_,.star false h⟩
  unfold Marked at ok
  push_neg at ok
  obtain ⟨i,u,v⟩ := ok
  obtain ⟨U,V,w⟩ := MixOrder.orient x i
  refine ⟨_,.raw w (all i) u v ?_⟩
  by_contra! h
  apply g.1
  apply TrioNext.law.trans _ w.2
  refine ⟨![1,2,0],by decide,?_⟩
  intro r
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) r with rfl|rfl|rfl
  · exact h.1
  · exact h.2
  exact all i

#print axioms chooseStar
#print axioms chooseTwo
#print axioms chooseOne
end TreeThree.DoubleStar
end
