import TreeThree.MarkedLength

/-! The occurrence of an arm properly above the upper star is
upward closed, including on triples outside the product. -/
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

def Raised (k : Nat) (x : Trio) :=
  ∃ i, E (B k) (x i) ∧ (B k).n < (x i).n

def Strict (k : Nat) (x : Trio) := Product k x ∧ Raised k x
def Pairs (k : Nat) (x : Trio) := Product k x ∧ ¬ Raised k x

theorem Raised.map (h : Raised k x) (e : Match x y) : Raised k y := by
  obtain ⟨i,h,l⟩ := h
  obtain ⟨f,_,g⟩ := e
  exact ⟨f i,ProfileTrees.law.trans h (g i),lt_of_lt_of_le l (ProfileTrees.mono (g i))⟩

theorem raised (g : Both x ![W,T,V]) (w : top k W) (t : mid k T) (v : mid k V) :
    Raised k x ↔ (B k).n < W.n := by
  refine ⟨fun a => ?_,fun a => Raised.map (x:=![W,T,V]) ⟨0,w.1,a⟩ g.2⟩
  obtain ⟨i,e,l⟩ := a.map g.1
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact l
  · exact (t.2 e).elim
  exact (v.2 e).elim

theorem bTop (hk : 6 ≤ k) : top k (B k) := by
  refine ⟨ProfileTrees.law.refl _,?_⟩
  intro e
  exact (JointWarm.mid hk).2 (TrioNext.reverse e (by rw [jSize,bSize]))

theorem literal (hk : 6 ≤ k) (g : Both x ![B k,T,V]) (t : mid k T) (v : mid k V) :
    Pairs k x :=
  ⟨⟨_,_,_,g,bTop hk,t,v⟩,fun h => (Nat.lt_irrefl _) ((raised g (bTop hk) t v).mp h)⟩

theorem Pairs.orient (h : Pairs k x) :
    ∃ C D, Both x ![B k,C,D] ∧ mid k C ∧ mid k D ∧ C.n ≤ D.n := by
  obtain ⟨⟨W,T,V,g,w,t,v⟩,n⟩ := h
  have l : W.n ≤ (B k).n := le_of_not_gt (fun a => n ((raised g w t v).mpr a))
  have a := TrioNext.reverse w.1 (le_antisymm (ProfileTrees.mono w.1) l)
  rcases le_total T.n V.n with e|e
  · exact ⟨_,_,⟨TrioNext.law.trans g.1 (MixOrder.vec a (ProfileTrees.law.refl T)
      (ProfileTrees.law.refl V)),TrioNext.law.trans (MixOrder.vec w.1 (ProfileTrees.law.refl T)
      (ProfileTrees.law.refl V)) g.2⟩,t,v,e⟩
  exact ⟨_,_,⟨TrioNext.law.trans g.1 (MixOrder.either a (.inr ⟨ProfileTrees.law.refl T,
    ProfileTrees.law.refl V⟩)),TrioNext.law.trans (MixOrder.either w.1 (.inr
    ⟨ProfileTrees.law.refl V,ProfileTrees.law.refl T⟩)) g.2⟩,v,t,e⟩

theorem expand (hk : 6 ≤ k) (x) (h : Product k x) (n : ¬ Raised k x) :
    ∃ y, Product k y ∧ ¬ Raised k y ∧ cost y = cost x + 1 ∧ Match x y := by
  obtain ⟨C,D,g,c,d,_⟩ := Pairs.orient ⟨h,n⟩
  let y : Trio := ![B k,up C,D]
  have a : Pairs k y := literal hk ⟨TrioNext.law.refl _,TrioNext.law.refl _⟩
    (JointWarm.Middle.raise hk c) d
  refine ⟨y,a.1,a.2,?_,TrioNext.law.trans g.1 (MixOrder.vec (ProfileTrees.law.refl _)
    (upIn C) (ProfileTrees.law.refl _))⟩
  rw [g.price,show cost y = (B k).n+(up C).n+D.n from rfl,upSize]
  omega

#print axioms Raised.map
#print axioms raised
#print axioms bTop
#print axioms literal
#print axioms Pairs.orient
#print axioms expand
end TreeThree.MiddleCut
end
