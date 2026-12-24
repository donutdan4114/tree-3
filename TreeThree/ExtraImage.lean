import TreeThree.ExtraPair
import TreeThree.SlotImage
import TreeThree.ExtraWarm

/-! When the upper slot is absent, pack all three arms beside
a single marker. Otherwise encode the two middle arms as a pair. -/
noncomputable section
namespace TreeThree.Extra
open TreeResearch
open ProfileTrees (E)
open RayShape (node project align child bush up chain bushSize total)
open StarWarm (A B X J more fitsA leaves noSmall)
open UnaryWarm (D aSize bSize jSize dSize ad)
open UnaryCube (Spine)
open FullCode (full fullIn fullDegree spine)
open GuardPair (fork forkSize left)
open MixPair (double pack)
open ArmReplay (stem stemIn stemCancel)
open QuadPhase (Trio Match cost)
open MixOrder (Both)
open StarSpare (High)
open StarTypes (Two low pad Kit)
variable {k i j n s : Nat} {T U V W L T' U' V' W' L' : Tree 1} {x y p q : Trio}
  {c : Tree 1 → Tree 1}
local notation "Q" => (full (k+1) 3)
local notation "R" => (full (k+1) 6)
local notation "F" => (double (A k))
local notation "H" => (double R)

def allMid (k : Nat) (x : Trio) := ![D k,D k,StarSpare.pack (B k) x]
def mixed (k : Nat) (W L U : Tree 1) := ![L,U,fork (B k) W]

inductive Image (k : Nat) (c : Tree 1 → Tree 1) (x : Trio) : Trio → Prop
  | low {T U V} : Both x ![T,U,V] → ¬ E (A k) T →
      Image k c x (StarTypes.low (B k) T U V)
  | mid : (∀ i, ¬ E (B k) (x i)) → Image k c x (allMid k x)
  | upper {W T V L U} : Both x ![W,T,V] → Pair k c T V L U → Image k c x (mixed k W L U)

private theorem switch (W U V : Tree 1) : Match ![W,U,V] ![W,V,U] :=
  MixOrder.either (ProfileTrees.law.refl _)
    (.inr ⟨ProfileTrees.law.refl _,ProfileTrees.law.refl _⟩)

theorem choose (a : ¬ Match ![B k,B k,A k] x) (b : ¬ Match ![B k,X k,Q] x) :
    ∃ p, Image k c x p := by
  by_cases all : High (A k) x
  swap
  · unfold High at all
    push_neg at all
    obtain ⟨i,m⟩ := all
    obtain ⟨U,V,h⟩ := MixOrder.orient x i
    exact ⟨_,.low h m⟩
  by_cases mid : ∀ i, ¬ E (B k) (x i)
  · exact ⟨_,.mid mid⟩
  push_neg at mid
  obtain ⟨i,w⟩ := mid
  let W := x i
  obtain ⟨T,V,h⟩ := MixOrder.orient x i
  have arms := all.map h.1
  have t : ¬ E (B k) T :=
    fun e => a (TrioNext.law.trans (MixOrder.vec w e (arms 2)) h.2)
  have v : ¬ E (B k) V :=
    fun e => a (TrioNext.law.trans (MixOrder.either w (.inr ⟨e,arms 1⟩)) h.2)
  by_cases l : E (X k) T
  swap
  · obtain ⟨L,z⟩ := UnaryCube.encode l
    exact ⟨_,.upper h (.unary z v)⟩
  by_cases r : E (X k) V
  swap
  · obtain ⟨L,z⟩ := UnaryCube.encode r
    have e : Both x ![W,V,T] :=
      ⟨TrioNext.law.trans h.1 (switch _ _ _),TrioNext.law.trans (switch _ _ _) h.2⟩
    exact ⟨_,.upper e (.unary z t)⟩
  have ban : ¬ Match ![B k,X k,Q] ![W,T,V] := fun e => b (TrioNext.law.trans e h.2)
  exact ⟨_,.upper h (.rank (fun u => ban (MixOrder.either w (.inr ⟨r,u⟩)))
    (fun u => ban (MixOrder.vec w l u)))⟩
open Slot (HighOne)
theorem middle (hk : 6 ≤ k) (x j) : HighOne k (pad (allMid k x) j) := by
  have u : E (B k) (pad (allMid k x) j 2) :=
    ProfileTrees.law.trans (child (Fin.cons (B k) x : Fin 4 → Tree 1) 0) (stemIn _ j)
  have m : ¬ E (B k) (D k) := ((UnaryWarm.quietA k).graft (by omega : 2+1 < k+1)).1
  refine ⟨?_,m,m,u⟩
  intro i
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact ad _
  · exact ad _
  exact ProfileTrees.law.trans (fitsA _) u

theorem Pair.one (hk : 6 ≤ k) (kit : Kit (k+1) 2 c) (a : Pair k c T V L U) (W j) :
    HighOne k (pad (mixed k W L U) j) := by
  have u : E (B k) (pad (mixed k W L U) j 2) :=
    ProfileTrees.law.trans (left _ _) (stemIn _ _)
  refine ⟨?_,(a.first hk).2.1,(a.second hk kit).2,u⟩
  intro i
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact (a.first hk).1
  · exact ProfileTrees.law.trans (Extra.first _) (a.second hk kit).1
  exact ProfileTrees.law.trans (fitsA _) u

theorem Image.separate (hk : 6 ≤ k) (kit : Kit (k+1) 2 c) (a : Image k c x p)
    (h : ExtraWarm.Good k y) (j) : ¬ Match y (pad p j) := by
  intro e
  cases a with
  | low _ l => exact (StarTypes.lowFacts l _ _ _ _).1 (h.1.1.map e)
  | mid =>
    obtain ⟨i,l,n,u,v⟩ := h.2
    obtain ⟨f,inj,g⟩ := e
    have fixed (i) (m : ¬ E (y i) (D k)) : f i = 2 := by
      have r := g i
      rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) (f i) with t|t|t
      · rw [t] at r; exact (m r).elim
      · rw [t] at r; exact (m r).elim
      exact t
    exact n (inj ((fixed i u).trans (fixed l v).symm))
  | upper _ z =>
    rcases h.1.2 with l|r
    · exact (z.one hk kit _ _).few (l.map e)
    obtain ⟨f,inj,g⟩ := e
    obtain ⟨i,t⟩ := Finite.surjective_of_injective inj 0
    have edge := g i
    rw [t] at edge
    obtain ⟨_,b,m,d⟩ := z.first hk
    rcases r i with v|v|v
    · exact b (ProfileTrees.law.trans v edge)
    · exact m (ProfileTrees.law.trans v edge)
    exact d (ProfileTrees.law.trans v edge)

#print axioms choose
#print axioms middle
#print axioms Pair.one
#print axioms Image.separate
end TreeThree.Extra
end
