import TreeThree.JointBase

/-! Protect the triple with a middle arm C missing the elongated star.
Among the two remaining slots V is middle and L is unrestricted.
The four images keep a low arm, pack a whole triple, guard one
middle arm, or pack two middle arms. -/
noncomputable section
namespace TreeThree.JointQuiet
open TreeResearch
open ProfileTrees (E)
open RayShape (child up upIn upSize)
open QuadPhase (Trio Match cost)
open StarWarm (A B J fitsA noSmall)
open GuardPair (fork left right forkSize)
open StarTypes (Two low)
open UnaryWarm (Quiet aSize bSize jSize)
open StarSpare (High)
open MixOrder (Both)
open MixPair (pack double)
open Slot (HighOne)
open TrioMore (Three)
variable {k n : Nat} {P C V L T U W T' U' W' Z : Tree 1} {x y p q : Trio}
local notation "F" => (pack (B k) (J k) L)
local notation "G" => (pack (J k) C V)
local notation "H" => (double G)

inductive Image (k : Nat) (C V L : Tree 1) (x : Trio) : Trio → Prop where
  | low {T U W} : Both x ![T,U,W] → ¬ E (A k) T →
      Image k C V L x (StarTypes.low (B k) T U W)
  | whole : (∀ i, ¬ E (pack (B k) (J k) L) (x i)) →
      Image k C V L x ![up C, up C, StarSpare.pack (pack (B k) (J k) L) x]
  | raw {W T U} : Both x ![W,T,U] → E (A k) T → Quiet k T → ¬ E C T → ¬ E (B k) U →
      Image k C V L x ![T, fork (double (pack (J k) C V)) U, fork (B k) W]
  | pair {W T U} : Both x ![W,T,U] → ¬ E (B k) T → ¬ E (B k) U →
      ¬ E (pack (J k) C V) T → ¬ E (pack (J k) C V) U →
      Image k C V L x ![C, pack (pack (J k) C V) T U, fork (B k) W]

theorem contains (C V L) :
    E C (pack C V L) ∧ E V (pack C V L) ∧ E L (pack C V L) :=
  ⟨child ![C,V,L] 0,child ![C,V,L] 1,child ![C,V,L] 2⟩

private theorem switch (W T U : Tree 1) : Match ![W,T,U] ![W,U,T] :=
  MixOrder.either (ProfileTrees.law.refl _)
    (.inr ⟨ProfileTrees.law.refl _,ProfileTrees.law.refl _⟩)

private theorem raw (a : ¬ Match ![P,J k,J k] x) (b : ¬ Match ![C,V,L] x)
    (g : Both x ![W,T,U]) (p : E P W) (w : E L W) (t : E (A k) T)
    (l : ¬ E (B k) T) (r : ¬ E (B k) U) (m : E G U) :
    ∃ p, Image k C V L x p := by
  obtain ⟨y,_,v⟩ := contains (J k) C V
  refine ⟨_,.raw g t ⟨l,?_⟩ ?_ r⟩
  · intro j
    exact a (TrioNext.law.trans (MixOrder.vec p j (ProfileTrees.law.trans y m)) g.2)
  intro c
  apply b
  apply TrioNext.law.trans _ g.2
  refine ⟨![1,2,0],by decide,?_⟩
  intro i
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact c
  · exact ProfileTrees.law.trans v m
  exact w

theorem choose (p : E P (B k) ∨ E P (J k))
    (op : ¬ Match ![B k,B k,A k] x) (a : ¬ Match ![P,J k,J k] x)
    (b : ¬ Match ![C,V,L] x) : ∃ p, Image k C V L x p := by
  by_cases all : High (A k) x
  swap
  · unfold High at all
    push_neg at all
    obtain ⟨i,m⟩ := all
    obtain ⟨U,W,h⟩ := MixOrder.orient x i
    exact ⟨_,.low h m⟩
  by_cases absent : ∀ i, ¬ E F (x i)
  · exact ⟨_,.whole absent⟩
  push_neg at absent
  obtain ⟨i,w⟩ := absent
  obtain ⟨T,U,g⟩ := MixOrder.orient x i
  obtain ⟨b0,j0,l0⟩ := contains (B k) (J k) L
  have e := ProfileTrees.law.trans b0 w
  have d := ProfileTrees.law.trans l0 w
  have s : E P (x i) := p.elim (fun z => ProfileTrees.law.trans z e)
    (fun z => ProfileTrees.law.trans z (ProfileTrees.law.trans j0 w))
  have h := all.map g.1
  have l : ¬ E (B k) T := fun t =>
    op (TrioNext.law.trans (MixOrder.vec e t (h 2)) g.2)
  have r : ¬ E (B k) U := fun u =>
    op (TrioNext.law.trans (MixOrder.either e (.inr ⟨u,h 1⟩)) g.2)
  by_cases u : E G U
  · exact raw a b g s d (h 1) l r u
  by_cases t : E G T
  · have g' : Both x ![x i,U,T] :=
      ⟨TrioNext.law.trans g.1 (switch _ _ _),TrioNext.law.trans (switch _ _ _) g.2⟩
    exact raw a b g' s d (h 2) r l t
  exact ⟨_,.pair g l r t u⟩

#print axioms contains
#print axioms choose
end TreeThree.JointQuiet
end
