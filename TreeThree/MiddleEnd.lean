import TreeThree.MiddleSplit

/-! After the initial ZYY of the strict product all remaining
upper arms must contain a unary parent over E. -/
noncomputable section
namespace TreeThree.MiddleCut
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (bush bushSize up upIn upSize)
open StarWarm (B J leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open TrioMore (Three)
open TrioNext (Opt Live)
open MixOrder (Both)
open MarkedCut (Product top mid Later)
variable {k s r : Nat} {C D W T V : Tree 1} {x y z p : Trio}
  {pre xs ys ws : List Trio}

def start (k : Nat) : Trio := ![bush (k+3),J k,J k]
def stop (k : Nat) : Trio := ![up (B k),J k,J k]

theorem stopOK (hk : 6 ≤ k) : Strict k (stop k) ∧ ¬ Match (start k) (stop k) := by
  obtain ⟨e,l,u⟩ := JointWarm.above hk
  have j := JointWarm.mid hk
  refine ⟨⟨⟨_,_,_,⟨TrioNext.law.refl _,TrioNext.law.refl _⟩,
    ⟨e,u⟩,j,j⟩,⟨0,e,l⟩⟩,?_⟩
  rintro ⟨f,_,h⟩
  have a := h 0
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) (f 0) with w|w|w <;> rw [w] at a
  · have c : E (bush (k+3)) (B k) := SecondLift.branchDive (by omega : 2 ≤ k+3) a
    exact noSmall (by rw [bSize,bushSize]; omega) c
  · exact noSmall (T:=bush (k+3)) (U:=J k) (by rw [bushSize,jSize]; omega) a
  exact noSmall (T:=bush (k+3)) (U:=J k) (by rw [bushSize,jSize]; omega) a

theorem least (hk : 6 ≤ k) (a : Strict k x) (miss : ¬ Match (start k) x) :
    Match (stop k) x := by
  obtain ⟨⟨W,T,V,g,w,t,v⟩,n⟩ := a
  have l := (raised g w t v).mp n
  have sub : E (up (B k)) W := by
    by_contra h
    obtain ⟨r,u,p⟩ := UpperStar.star hk w.1 w.2 h
    have le := ProfileTrees.mono u
    rw [bSize] at l
    rw [bushSize] at le
    have z := ProfileTrees.law.trans (StarWarm.more (by omega : k+3 ≤ k+2+r)) p
    exact miss (TrioNext.law.trans (MixOrder.vec z t.1 v.1) g.2)
  exact TrioNext.law.trans (MixOrder.vec sub t.1 v.1) g.2

theorem last (eq : k = leaves-1) (a : Opt (Trio.initial+2) (Strict k) (z::xs))
    (first : Both z (start k)) : ∃ ls p, xs = ls++[p] ∧ Both p (stop k) := by
  have hk : 6 ≤ k := by subst k; decide
  have sub := TrioNext.Opt.suffix (pre:=[z]) (tail:=xs) a
  have ok : Live (Strict k) [z] (stop k) := by
    refine ⟨(stopOK hk).1,?_⟩
    intro p m e
    rw [List.mem_singleton.mp m] at e
    exact (stopOK hk).2 (TrioNext.law.trans first.2 e)
  have hit := sub.maxed.initial TrioNext.law ok (by
    have t : Trio.initial = 3*k+8 := by subst k; decide
    rw [stop,cost3,jSize,upSize,bSize,t]
    omega)
  obtain ⟨p,m,h,l⟩ := hit
  obtain ⟨ls,rs,rfl⟩ := List.append_of_mem m
  refine ⟨ls,p,?_,l,h⟩
  cases rs with
  | nil => rfl
  | cons w ws =>
    have member : w ∈ ls++p::w::ws := List.mem_append_right _ (.tail _ (.head _))
    have b := sub.2.1 _ member
    have c := least hk b.1 (fun e => b.2 z (.head _) (TrioNext.law.trans first.1 e))
    have tail := TrioNext.Opt.suffix (pre:=ls) (tail:=p::w::ws) sub
    exact (tail.1.2.1 w (.head _) (TrioNext.law.trans l c)).elim

#print axioms stopOK
#print axioms least
#print axioms last
end TreeThree.MiddleCut
end
