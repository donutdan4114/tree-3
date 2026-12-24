import TreeThree.JointQuietReflect

/-! Each source subtree is used once. The same guards handle a
first upper arm or an elongated arm in the second triple. -/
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

theorem Image.price (size : cost ![C,V,L] ≤ 2*(3*k+8)) (a : Image k C V L x p) :
    cost p ≤ cost x + 20*(3*k+8) := by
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

theorem code (hk : 6 ≤ k) (p : E P (B k) ∨ E P (J k)) (h : E (A k) C)
    (b : ¬ E (B k) C) (j : ¬ E (J k) C) (v : ¬ E (B k) V)
    (size : cost ![C,V,L] ≤ 2*(3*k+8)) :
    ∃ I, JointWarm.CodeWith k P ![C,V,L] I := by
  have a : Params k C V := ⟨hk,h,⟨b,j⟩,v⟩
  exact ⟨Image k C V L,fun _ => choose p,fun z => Image.price size z,
    fun z => Image.legal a z,fun z => Image.separate a z,fun z => Image.reflect a z⟩

#print axioms Image.price
#print axioms code
end TreeThree.JointQuiet
end
