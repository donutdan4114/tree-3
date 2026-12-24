import TreeThree.UpperBase

/-! Pack the three marked arms in the last slot. Only the last slot
receives the extra unary parents in each case. -/
noncomputable section
namespace TreeThree.JointPack
open TreeResearch
open ProfileTrees (E)
open RayShape (node project child bush bushSize up)
open StarWarm (A B J X fitsA leaves noSmall)
open UnaryWarm (aSize bSize jSize)
open GuardPair (fork forkSize left right)
open QuadPhase (Trio Match cost)
open MixOrder (Both)
open StarSpare (High pack)
open StarTypes (Two low)
open Slot (HighOne)
open JointWarm (Good CodeWith)
open TrioMore (Three)
variable {k i j n : Nat} {T U V W L M P T' U' V' W' : Tree 1} {x y p q z : Trio}
  {I : Trio → Tree 1 → Prop}

open ArmReplay (stem stemIn)
open StarTypes (pad)
open MixedDelay (copies)
structure Kit (k : Nat) (P : Tree 1) (z : Trio) (I : Trio → Tree 1 → Prop) : Prop where
  choose : ∀ x, High (A k) x → Marked k x → ¬ Match ![B k,B k,A k] x →
    ¬ Match ![P,J k,J k] x → ¬ Match z x → ∃ T, I x T
  box : ∀ {x L}, I x L → Box k L
  price : ∀ {x L}, I x L → cost (output k L) ≤ copies * cost x + copies
  branch : ∀ {x L T}, I x L → E L (up T) → E L T
  back : ∀ {x L y U}, I x L → I y U → E L U → Match x y

inductive Image (k : Nat) (I : Trio → Tree 1 → Prop) (x : Trio) : Trio → Prop where
  | low {T U V} : Both x ![T,U,V] → ¬ E (A k) T →
      Image k I x (StarTypes.low (B k) T U V)
  | raw {T U V} : Both x ![T,U,V] → E (A k) T → ¬ E (B k) T → ¬ E (J k) T →
      (¬ E (B k) U ∨ ¬ E (B k) V) → Image k I x (StarTypes.low (J k) T U V)
  | single {T} : I x T → Image k I x ![J k,B k,T]

theorem Kit.chooseImage (kit : Kit k P z I) (x)
    (a : ¬ Match ![B k,B k,A k] x) (b : ¬ Match ![P,J k,J k] x) (g : ¬ Match z x) :
    ∃ p, Image k I x p := by
  by_cases all : High (A k) x
  swap
  · unfold High at all
    push_neg at all
    obtain ⟨i,h⟩ := all
    obtain ⟨U,V,w⟩ := MixOrder.orient x i
    exact ⟨_,.low w h⟩
  by_cases ok : Marked k x
  · obtain ⟨T,l⟩ := kit.choose x all ok a b g
    exact ⟨_,.single l⟩
  unfold Marked at ok
  push_neg at ok
  obtain ⟨i,u,v⟩ := ok
  obtain ⟨U,V,w⟩ := MixOrder.orient x i
  refine ⟨_,.raw w (all i) u v ?_⟩
  by_contra! h
  apply a
  apply TrioNext.law.trans _ w.2
  refine ⟨![1,2,0],by decide,?_⟩
  intro r
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) r with rfl|rfl|rfl
  · exact h.1
  · exact h.2
  exact all i

theorem avoidStem (hk : 6 ≤ k) (m : ¬ E (B k) T) (i) : ¬ E (B k) (stem T i) := by
  induction i with
  | zero => exact m
  | succ i ih => exact fun e => ih (SecondLift.branchDive (by omega : 2 ≤ k+2) e)

theorem Box.extend (hk : 6 ≤ k) (a : Box k T) (i) : Box k (stem T i) :=
  ⟨ProfileTrees.law.trans a.1 (stemIn _ _),avoidStem hk a.2.1 _,
    a.2.2.trans_le (ProfileTrees.mono (stemIn _ _))⟩

theorem turn (k T i) : Both (pad ![J k,B k,T] i) (output k (stem T i)) :=
  ⟨MixOrder.either (ProfileTrees.law.refl _) (.inr ⟨ProfileTrees.law.refl _,ProfileTrees.law.refl _⟩),
    MixOrder.either (ProfileTrees.law.refl _) (.inr ⟨ProfileTrees.law.refl _,ProfileTrees.law.refl _⟩)⟩

theorem padded (hk : 6 ≤ k) (h : E (A k) T) (b : ¬ E (B k) T) (m : ¬ E (J k) T)
    (u : ¬ E (B k) U ∨ ¬ E (B k) V) (i) : Raw k (pad (low (J k) T U V) i) := by
  have g := raw hk h b m u
  let y := low (J k) T U V
  have incl : Match y (pad y i) := MixOrder.vec (ProfileTrees.law.refl _)
    (ProfileTrees.law.refl _) (stemIn _ _)
  refine ⟨g.all.map incl,?_,fun a => (a 0).elim b m,g.large.map incl⟩
  have back (j) (e : E (B k) (pad y i j)) : E (B k) (y j) := by
    rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) j with rfl|rfl|rfl
    · exact e
    · exact e
    exact Classical.byContradiction fun t => avoidStem hk t i e
  rintro ⟨l,r,n,s,v⟩
  exact g.few ⟨l,r,n,back _ s,back _ v⟩
#print axioms Kit.chooseImage
#print axioms avoidStem
#print axioms Box.extend
#print axioms turn
#print axioms padded
end TreeThree.JointPack
end
