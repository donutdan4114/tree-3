import TreeThree.MarkedLow

/-! The old additive charge is now paid at an arbitrary first
unmarked allowance. All four images stay below the cut. -/
noncomputable section
namespace TreeThree.MarkedCut
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (bush up upIn upSize)
open StarWarm (A B J leaves high fitsA)
open UnaryWarm (aSize bSize jSize Quiet cost3)
open GuardPair (fork left forkSize)
open QuadPhase (Trio Match Play cost)
open TrioMore (Three)
open TrioNext (Opt)
open JointPack (Marked)
open StarSpare (High)
open MixOrder (Both)
variable {k s r : Nat} {C V L T W U : Tree 1} {x y z p q : Trio}
  {pre xs ys ws : List Trio}

open JointQuiet (Image Params)
open MixPair (pack double)
local notation "F" => (pack (B k) (J k) L)
local notation "G" => (pack (J k) C V)
local notation "H" => (double G)

theorem price (large : 2*(3*k+8) ≤ s) (size : cost ![C,V,L] ≤ s) (a : Image k C V L x p) :
    cost p ≤ cost x + 3*s := by
  change C.n+V.n+L.n ≤ _ at size
  cases a with
  | @low T U W g _ =>
    change T.n+(fork (B k) U).n+(fork (B k) W).n ≤ _
    rw [forkSize,forkSize,bSize,g.price]
    omega
  | whole =>
    change (up C).n+(up C).n+(StarSpare.pack F x).n ≤ _
    rw [upSize,StarSpare.packSize,MixPair.packSize,bSize,jSize]
    omega
  | @raw W T U g _ _ _ _ =>
    change T.n+(fork H U).n+(fork (B k) W).n ≤ _
    rw [forkSize,forkSize,MixPair.doubleSize,MixPair.packSize,bSize,jSize,g.price]
    omega
  | @pair W T U g _ _ _ _ =>
    change C.n+(pack G T U).n+(fork (B k) W).n ≤ _
    rw [MixPair.packSize,MixPair.packSize,forkSize,bSize,jSize,g.price]
    omega

theorem imageLate (a : Params k C V) (z : Image k C V L x p)
    (ok : Three x) : Later k p := by
  have firstOK : JointWarm.Good k (first k) :=
    ⟨(DoubleStar.introRows (show first k ∈ FiveRows.rows k from .head _)).1,
      .inl (DoubleStar.two _)⟩
  refine ⟨⟨z.legal a ok,z.separate a firstOK⟩,?_⟩
  intro mark
  cases z with
  | low _ h => exact h (DoubleStar.allHigh mark 0)
  | whole => exact (mark 0).elim (a.quiet.up a.big).1 (a.quiet.up a.big).2
  | raw _ _ t _ _ => exact (mark 0).elim t.1 t.2
  | pair _ _ _ _ _ => exact (mark 0).elim a.quiet.1 a.quiet.2

theorem avoid (a : Params k C V) (z : Image k C V L x p) :
    ¬ Match (fill (up C) (J k) W) p := by
  have no {q : Trio} (e : Match (fill (up C) (J k) W) q)
      (miss : ¬ E (J k) (q 0)) : E (up C) (q 0) := by
    obtain ⟨f,inj,s⟩ := e
    obtain ⟨i,t⟩ := Finite.surjective_of_injective inj 0
    have h := s i
    rw [t] at h
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact h
    · exact (miss h).elim
    exact (miss (ProfileTrees.law.trans (left _ _) h)).elim
  intro e
  cases z with
  | low _ m =>
    have all : High (A k) (fill (up C) (J k) W) := by
      intro i
      rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
      · exact ProfileTrees.law.trans a.high (upIn _)
      · exact high _ _
      exact ProfileTrees.law.trans (high _ _) (left _ _)
    exact m (all.map e 0)
  | whole =>
    have two : StarTypes.Two (J k) (fill (up C) (J k) W) :=
      ⟨1,2,by decide,ProfileTrees.law.refl _,left _ _⟩
    obtain ⟨i,j,n,l,r⟩ := two.map e
    have only (i) (h : E (J k) (![up C,up C,StarSpare.pack F x] i)) : i = 2 := by
      rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
      · exact ((a.quiet.up a.big).2 h).elim
      · exact ((a.quiet.up a.big).2 h).elim
      rfl
    exact n ((only _ l).trans (only _ r).symm)
  | raw _ _ t m _ => exact m (ProfileTrees.law.trans (upIn _) (no e t.2))
  | pair _ _ _ _ _ =>
    exact StarWarm.noSmall (by rw [upSize]; omega : C.n < (up C).n)
      (no e a.quiet.2)

#print axioms price
#print axioms imageLate
#print axioms avoid
end TreeThree.MarkedCut
end
