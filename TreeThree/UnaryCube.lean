import TreeThree.UnaryCubeImage
import TreeThree.PrefixReplay

/-! The bound for the coded slot is linear in its vertex count.
The two guards share the fixed cost of the larger star. -/
noncomputable section
namespace TreeThree.UnaryCube
open TreeResearch
open ProfileTrees (E)
open RayShape (node project align child bush up chain bushSize total)
open StarWarm (graft high more leaves)
open FullCode (spine spineSize spineIn spineOrder)
open GuardPair (fork forkSize)
open ArmReplay (stem stemIn stemCancel)
open QuadPhase (Trio Match cost)
open MixOrder (Both)
open StarSpare (High)
open StarTypes (Two low pad)
variable {k m n i j : Nat} {T U V W T' U' V' W' : Tree 1} {x y p q : Trio}

local notation "A" => (bush (k+1))
local notation "B" => (bush (k+2))
local notation "X" => (up A)
local notation "Y" => (StarForms.Elong (k+1))
local notation "D" => (graft 2 A)
open MixedDelay (copies)
open TrioMore (Three)

private theorem lowCost (T U V W : Tree 1) :
    cost (low T U V W) = U.n+V.n+W.n+2*T.n+2 := by
  change U.n+(fork T V).n+(fork T W).n = _
  rw [forkSize,forkSize]
  omega

theorem Image.bound (hk : 2 ≤ k) (budget : 2*(B).n+2 ≤ n) (a : Image k x p) :
    cost p ≤ n*cost x+n := by
  rw [bushSize] at budget
  have pos : 0 < n := by omega
  cases a with
  | low l _ =>
    rw [lowCost,bushSize]
    have := Nat.le_mul_of_pos_left (cost x) pos
    have := l.price
    omega
  | @coded T U V W l w _ =>
    rw [lowCost,StarForms.elongatedSize (by omega),bushSize,l.price,
      Nat.mul_add n,Nat.mul_add n]
    have := w.size.trans (Nat.mul_le_mul_right T.n (show k+2 ≤ n by omega))
    have := Nat.le_mul_of_pos_left U.n pos
    have := Nat.le_mul_of_pos_left V.n pos
    omega

theorem Image.legal (hk : 2 ≤ k) (a : Image k x p) (ok : Three x) : Three p := by
  cases a with
  | @low T U V g _ =>
    have small : Three ![T,U,V] := by
      obtain ⟨f,inj,h⟩ := g.1
      intro i
      obtain ⟨u,rfl⟩ := Finite.surjective_of_injective inj i
      exact (ok u).trans (ProfileTrees.mono (h u))
    intro i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact small 0
    · exact GuardPair.forkBig _ _
    exact GuardPair.forkBig _ _
  | @coded T U V W _ w _ =>
    have big : 3 ≤ (A).n := by rw [bushSize]; omega
    intro i
    exact big.trans (ProfileTrees.mono (codedHigh w U V 0 i))

private theorem budget {d : Nat} (eq : k+2 = d+1) (pay : 2*(bush (d+1)).n+2 ≤ copies) :
    2*(B).n+2 ≤ copies := by rw [eq]; exact pay

theorem code :
    PrefixReplay.Code ![up (bush leaves),up (bush leaves),up (bush leaves)]
      (Good (leaves-1)) (Image (leaves-1)) := by
  have big : 2 ≤ leaves-1 := by decide
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x a b
    exact choose (k:=leaves-1) a b
  · intro x p g
    exact g.bound big (budget (d:=leaves) rfl MixedDelay.fee.2.1)
  · intro x p g
    exact g.legal big
  · intro x p y g
    exact g.separate big
  intro x p y q i j g
  exact g.reflect big

#print axioms Image.bound
#print axioms Image.legal
#print axioms code
end TreeThree.UnaryCube
end
