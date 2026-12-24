import TreeThree.JointQuietTypes
import TreeThree.UnaryCube

/-! Only the low case has two upper arms. Every other case
has the upper arm last and a quiet arm first. -/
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

structure Params (k : Nat) (C V : Tree 1) : Prop where
  big : 6 ≤ k
  high : E (A k) C
  quiet : Quiet k C
  mid : ¬ E (B k) V

theorem Params.midG (a : Params k C V) : ¬ E (B k) G :=
  Slot.noLarge a.big (MixedWarm.kitX a.big).bn a.quiet.1 a.mid

private theorem forkMid (hk : 6 ≤ k) (a : ¬ E (B k) T) (b : ¬ E (B k) U) :
    ¬ E (B k) (fork T U) := by
  intro h
  rcases RayShape.project h with ⟨p,inj,_⟩|⟨i,e⟩
  · have le : k+2 ≤ 2 := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
    omega
  rcases (by decide : ∀ i : Fin 2, i=0 ∨ i=1) i with rfl|rfl
  · exact a e
  exact b e

private theorem one (l : E (A k) T) (r : E (A k) U)
    (m : ¬ E (B k) T) (n : ¬ E (B k) U) (w : E (B k) W) : HighOne k ![T,U,W] := by
  refine ⟨?_,m,n,w⟩
  intro i
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact l
  · exact r
  exact ProfileTrees.law.trans (fitsA _) w

theorem wholeOne (hk : 6 ≤ k) (h : E (A k) C) (b : Quiet k C) (L x) :
    HighOne k ![up C,up C,StarSpare.pack (pack (B k) (J k) L) x] := by
  have u := ProfileTrees.law.trans h (upIn _)
  have t := (b.up hk).1
  exact one u u t t (ProfileTrees.law.trans (contains (B k) (J k) L).1
    (child (Fin.cons (pack (B k) (J k) L) x : Fin 4 → Tree 1) 0))

theorem rawOne (a : Params k C V) (h : E (A k) T) (t : Quiet k T)
    (u : ¬ E (B k) U) (W) : HighOne k ![T, fork H U, fork (B k) W] := by
  have c := ProfileTrees.law.trans a.high (contains (J k) C V).2.1
  exact one h (ProfileTrees.law.trans c (ProfileTrees.law.trans (left _ _) (left _ _))) t.1
    (forkMid a.big (forkMid a.big a.midG a.midG) u) (left _ _)

theorem pairOne (a : Params k C V) (t : ¬ E (B k) T) (u : ¬ E (B k) U)
    (W) : HighOne k ![C, pack G T U, fork (B k) W] := by
  have c := ProfileTrees.law.trans a.high (contains (J k) C V).2.1
  exact one a.high (ProfileTrees.law.trans c (contains G T U).1) a.quiet.1
    (Slot.noLarge a.big a.midG t u) (left _ _)

theorem lowFacts (m : ¬ E (A k) T) (U W) :
    ¬ High (A k) (low (B k) T U W) ∧ Two (B k) (low (B k) T U W) :=
  ⟨fun h => m (h 0),1,2,by decide,left _ _,left _ _⟩

theorem Image.separate (a : Params k C V) (z : Image k C V L x p)
    (ok : JointWarm.Good k y) : ¬ Match y p := by
  intro e
  have miss {p : Trio} (one : HighOne k p) (t : Quiet k (p 0)) : ¬ Match y p := by
    intro m
    rcases ok.2 with h|⟨h,_⟩
    · exact one.few (h.map m)
    obtain ⟨f,inj,s⟩ := m
    obtain ⟨i,r⟩ := Finite.surjective_of_injective inj 0
    have edge := s i
    rw [r] at edge
    rcases h i with g|g
    · exact t.1 (ProfileTrees.law.trans g edge)
    exact t.2 (ProfileTrees.law.trans g edge)
  cases z with
  | low _ m => exact (lowFacts m _ _).1 (ok.1.map e)
  | whole => exact miss (wholeOne a.big a.high a.quiet L x) (a.quiet.up a.big) e
  | raw _ h t _ u => exact miss (rawOne a h t u _) t e
  | pair _ t u _ _ => exact miss (pairOne a t u _) a.quiet e

theorem Image.legal (a : Params k C V) (z : Image k C V L x p)
    (ok : Three x) : Three p := by
  have big : 3 ≤ (A k).n := by rw [aSize]; have := a.big; omega
  have allow {p : Trio} (one : HighOne k p) : Three p :=
    fun i => big.trans (ProfileTrees.mono (one.1 i))
  cases z with
  | low g m => exact UnaryCube.Image.legal (by have := a.big; omega) (.low g m) ok
  | whole => exact allow (wholeOne a.big a.high a.quiet L x)
  | raw _ h t _ u => exact allow (rawOne a h t u _)
  | pair _ t u _ _ => exact allow (pairOne a t u _)

#print axioms Params.midG
#print axioms wholeOne
#print axioms rawOne
#print axioms pairOne
#print axioms lowFacts
#print axioms Image.separate
#print axioms Image.legal
end TreeThree.JointQuiet
end
