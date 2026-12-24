import TreeThree.LeastReplay

/-! An interval of possible designated arms. The constraints need
only be hereditary above the specified least element. -/
noncomputable section
namespace TreeThree.LeastUpper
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
variable {k s r t : Nat} {L C D W T V U : Tree 1} {x y z p : Trio}
  {pre xs ys ws : List Trio}
variable {P : Tree 1 → Prop}

structure Domain (k : Nat) (L : Tree 1) (P : Tree 1 → Prop) : Prop where
  base : P L
  small : L.n ≤ k+6
  good : ∀ {W}, P W → top k W ∧ E L W
  close : ∀ {W U}, P W → E L U → E U W → P U

def Game (k : Nat) (P : Tree 1 → Prop) (x : Trio) :=
  ∃ W T V, Both x ![W,T,V] ∧ P W ∧ mid k T ∧ mid k V

def High (L : Tree 1) (x : Trio) := ∃ i, E L (x i) ∧ L.n < (x i).n

def First (k : Nat) (L : Tree 1) (P : Tree 1 → Prop) (x : Trio) := Game k P x ∧ High L x
def Last (k : Nat) (L : Tree 1) (P : Tree 1 → Prop) (x : Trio) := Game k P x ∧ ¬ High L x

def Cover (L : Tree 1) (P : Tree 1 → Prop) (W : Tree 1) :=
  P W ∧ W.n = L.n+1

def Ready (k : Nat) (L : Tree 1) (P : Tree 1 → Prop) (s : Nat) :=
  (L.n+2*(k+3)+2 ≤ s ∧ ∃ W, Cover L P W) ∨
  (L.n+2*(k+3)+1 ≤ s ∧ ∃ W U, Cover L P W ∧ Cover L P U ∧ ¬ E W U)

theorem Domain.top (a : Domain k L P) : MarkedCut.top k L := (a.good a.base).1

theorem Game.above (a : Domain k L P) (xg : Game k P x) : Above k L x := by
  obtain ⟨W,T,V,g,w,t,v⟩ := xg
  exact ⟨W,T,V,g,(a.good w).1,t,v,(a.good w).2⟩

theorem High.map (a : High L x) (e : Match x y) : High L y := by
  obtain ⟨i,h,l⟩ := a
  obtain ⟨f,_,g⟩ := e
  exact ⟨f i,ProfileTrees.law.trans h (g i),l.trans_le (ProfileTrees.mono (g i))⟩

theorem high (a : Domain k L P) (g : Both x ![W,T,V]) (w : P W) (t : mid k T) (v : mid k V) :
    High L x ↔ L.n < W.n := by
  refine ⟨fun h => ?_,fun l => High.map (x:=![W,T,V]) ⟨0,(a.good w).2,l⟩ g.2⟩
  obtain ⟨i,e,l⟩ := h.map g.1
  have c := ProfileTrees.law.trans a.top.1 e
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact l
  · exact (t.2 c).elim
  exact (v.2 c).elim

theorem literal (a : Domain k L P) (g : Both x ![L,T,V]) (t : mid k T) (v : mid k V) :
    Last k L P x := ⟨⟨_,_,_,g,a.base,t,v⟩,fun h => (Nat.lt_irrefl _) ((high a g a.base t v).mp h)⟩

theorem Last.orient (a : Domain k L P) (h : Last k L P x) :
    ∃ C D, Both x ![L,C,D] ∧ mid k C ∧ mid k D ∧ C.n ≤ D.n := by
  obtain ⟨⟨W,T,V,g,w,t,v⟩,n⟩ := h
  have l : W.n ≤ L.n := le_of_not_gt (fun q => n ((high a g w t v).mpr q))
  have aa := TrioNext.reverse (a.good w).2 (le_antisymm (ProfileTrees.mono (a.good w).2) l)
  rcases le_total T.n V.n with e|e
  · exact ⟨_,_,⟨TrioNext.law.trans g.1 (MixOrder.vec aa (ProfileTrees.law.refl T)
      (ProfileTrees.law.refl V)),TrioNext.law.trans (MixOrder.vec (a.good w).2 (ProfileTrees.law.refl T)
      (ProfileTrees.law.refl V)) g.2⟩,t,v,e⟩
  exact ⟨_,_,⟨TrioNext.law.trans g.1 (MixOrder.either aa (.inr ⟨ProfileTrees.law.refl T,
    ProfileTrees.law.refl V⟩)),TrioNext.law.trans (MixOrder.either (a.good w).2 (.inr
    ⟨ProfileTrees.law.refl V,ProfileTrees.law.refl T⟩)) g.2⟩,v,t,e⟩

theorem expand (a : Domain k L P) (hk : 6 ≤ k) (x) (h : Game k P x) (n : ¬ High L x) :
    ∃ y, Game k P y ∧ ¬ High L y ∧ cost y = cost x + 1 ∧ Match x y := by
  obtain ⟨C,D,g,c,d,_⟩ := Last.orient a ⟨h,n⟩
  let y : Trio := ![L,up C,D]
  have a : Last k L P y := literal a ⟨TrioNext.law.refl _,TrioNext.law.refl _⟩
    (JointWarm.Middle.raise hk c) d
  refine ⟨y,a.1,a.2,?_,TrioNext.law.trans g.1 (MixOrder.vec (ProfileTrees.law.refl _)
    (upIn C) (ProfileTrees.law.refl _))⟩
  rw [g.price,show cost y = L.n+(up C).n+D.n from rfl,upSize]
  omega

#print axioms Domain.top
#print axioms Game.above
#print axioms High.map
#print axioms high
#print axioms literal
#print axioms Last.orient
#print axioms expand
end TreeThree.LeastUpper
end
