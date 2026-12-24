import TreeThree.UnaryWarm
import TreeThree.MixedWarmBase

/-! If all three arms avoid the upper marker we can store the entire
triple beside it. Otherwise store just the two middle arms together. -/
noncomputable section
namespace TreeThree.Slot
open TreeResearch
open ProfileTrees (E)
open RayShape (bush up bushSize upSize child)
open StarWarm (A B X J graft leaves more)
open QuadPhase (Trio Match cost Play)
open MixOrder (Both)
open StarSpare (High pack)
open StarTypes (Two low pair)
open GuardPair (fork)
open TrioMore (Three)
variable {k s t n : Nat} {C F L T U V W T' U' V' W' : Tree 1}
variable {x y p q : Trio} {xs : List Trio}

def whole (k : Nat) (F : Tree 1) (x : Trio) := ![X k,X k,pack F x]

inductive Image (k : Nat) (C F : Tree 1) (x : Trio) : Trio → Prop where
  | low {L U V} : Both x ![L,U,V] → ¬ E (A k) L →
      Image k C F x (StarTypes.low (B k) L U V)
  | whole : (∀ i, ¬ E F (x i)) → Image k C F x (Slot.whole k F x)
  | pair {W U V} : Both x ![W,U,V] → ¬ E (B k) U → ¬ E (B k) V →
      ¬ E C U → ¬ E C V → Image k C F x (StarTypes.pair (A k) (B k) C U V W)

theorem choose (f : E (B k) F) (a : ¬ Match ![B k,B k,A k] x)
    (b : ¬ Match ![A k,C,F] x) : ∃ p, Image k C F x p := by
  by_cases all : High (A k) x
  swap
  · unfold High at all
    push_neg at all
    obtain ⟨i,m⟩ := all
    obtain ⟨U,V,h⟩ := MixOrder.orient x i
    exact ⟨_,.low h m⟩
  by_cases absent : ∀ i, ¬ E F (x i)
  · exact ⟨_,.whole absent⟩
  push_neg at absent
  obtain ⟨i,h⟩ := absent
  obtain ⟨U,V,g⟩ := MixOrder.orient x i
  have upper := ProfileTrees.law.trans f h
  have arms := all.map g.1
  refine ⟨_,.pair g ?_ ?_ ?_ ?_⟩
  · intro e
    exact a (TrioNext.law.trans (MixOrder.vec upper e (arms 2)) g.2)
  · intro e
    exact a (TrioNext.law.trans (MixOrder.either upper (.inr ⟨e,arms 1⟩)) g.2)
  · intro e
    apply b
    apply TrioNext.law.trans _ g.2
    refine ⟨![2,1,0],by decide,?_⟩
    intro j
    rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) j with rfl|rfl|rfl
    · exact arms 2
    · exact e
    exact h
  intro e
  apply b
  apply TrioNext.law.trans _ g.2
  refine ⟨![1,2,0],by decide,?_⟩
  intro j
  rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) j with rfl|rfl|rfl
  · exact arms 1
  · exact e
  exact h

theorem noLarge (hk : 6 ≤ k) (ban : ¬ E (B k) C) (u : ¬ E (B k) U)
    (v : ¬ E (B k) V) : ¬ E (B k) (MixPair.pack C U V) := by
  intro h
  rcases RayShape.project h with ⟨p,inj,_⟩|⟨i,e⟩
  · have le : k+2 ≤ 3 := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
    omega
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact ban e
  · exact u e
  exact v e

theorem gap (k) : ¬ E (B k) (A k) := StarWarm.noSmall (by rw [A,B,bushSize,bushSize]; omega)

theorem larger (c : E (A k) C) (U V) : (X k).n < (MixPair.pack C U V).n := by
  rw [MixPair.packSize,X,upSize]
  have := ProfileTrees.mono c
  have := U.nonempty
  omega

def HighOne (k : Nat) (x : Trio) : Prop :=
  High (A k) x ∧ ¬ E (B k) (x 0) ∧ ¬ E (B k) (x 1) ∧ E (B k) (x 2)

theorem wholeOne (f : E (B k) F) (x : Trio) : HighOne k (whole k F x) := by
  have h : E (B k) (pack F x) :=
    ProfileTrees.law.trans f (child (Fin.cons F x : Fin 4 → Tree 1) 0)
  refine ⟨?_,StarWarm.notBX _,StarWarm.notBX _,h⟩
  intro i
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact RayShape.upIn _
  · exact RayShape.upIn _
  exact ProfileTrees.law.trans (StarWarm.fitsA _) h

theorem pairOne (hk : 6 ≤ k) (c : E (A k) C) (ban : ¬ E (B k) C)
    (u : ¬ E (B k) U) (v : ¬ E (B k) V) (W) :
    HighOne k (pair (A k) (B k) C U V W) := by
  refine ⟨?_,gap _,noLarge hk ban u v,GuardPair.left _ _⟩
  intro i
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact ProfileTrees.law.refl _
  · exact ProfileTrees.law.trans c (child ![C,U,V] 0)
  exact ProfileTrees.law.trans (StarWarm.fitsA _) (GuardPair.left _ _)

theorem HighOne.fixed (h : HighOne k x) {i} (e : E (B k) (x i)) : i = 2 := by
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact (h.2.1 e).elim
  · exact (h.2.2.1 e).elim
  rfl

theorem HighOne.few (h : HighOne k x) : ¬ Two (B k) x := by
  rintro ⟨i,j,ne,a,b⟩
  exact ne ((h.fixed a).trans (h.fixed b).symm)

#print axioms choose
#print axioms noLarge
#print axioms gap
#print axioms larger
#print axioms wholeOne
#print axioms pairOne
#print axioms HighOne.fixed
#print axioms HighOne.few
end TreeThree.Slot
end
