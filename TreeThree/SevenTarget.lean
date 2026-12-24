import TreeThree.SevenTargetImage
import TreeThree.PrefixReplay

/-! A single allowance for all three image classes. Every suffix move
is copied the same number of times, regardless of its orientation. -/
noncomputable section
namespace TreeThree.SevenTarget
open TreeResearch
open ProfileTrees (E)
open RayShape (bush)
open FullCode (full)
open GuardPair (fork)
open QuadPhase (Trio cost)
open SevenKit (Kit row)
variable {r : Nat} {C L P Q : Tree 1} {x p : Trio} {c : Tree 1 → Tree 1}
local notation "A" => (bush (r+1))
local notation "B" => (bush (r+2))
local notation "Z" => (bush (r+3))
local notation "D" => (full (r+1) 2)
open StarWarm (leaves)
open MixedDelay (copies)
open TrioMore (Three)

theorem rowBound {n : Nat} (kit : Kit r L P Q c)
    (fit : 3*(D).n+12 ≤ n) (small : r+3 ≤ n) (ok : ∀ i, ¬ E L (x i)) :
    cost (row c x) ≤ n*cost x+n := by
  have b (i : Fin 3) : (c (x i)).n ≤ n*(x i).n+(D).n+4 :=
    (kit.fee _ (ok i)).trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ small) _) _)
  change (c (x 0)).n + (c (x 1)).n + (c (x 2)).n ≤
    n*((x 0).n+(x 1).n+(x 2).n)+n
  rw [Nat.mul_add,Nat.mul_add]
  have := b 0
  have := b 1
  have := b 2
  omega

theorem fee {n : Nat} (hr : 5 ≤ r) (budget : (r+1)*(full (r+1) 6).n + 2 ≤ n) :
    3*(D).n+12 ≤ n ∧ r+3 ≤ n ∧ 2*(B).n+2 ≤ n ∧ (Z).n+1 ≤ n := by
  have l := Nat.mul_le_mul_right (full (r+1) 6).n (show 6 ≤ r+1 by omega)
  have m := ProfileTrees.mono
    (FullCode.fullIn (d:=r+1) (by omega) (by decide : 2 ≤ 6))
  have u : (A).n ≤ (D).n := ProfileTrees.mono
    (FullCode.fullIn (by omega) (by decide : 1 ≤ 2))
  rw [RayShape.bushSize] at u
  rw [RayShape.bushSize,RayShape.bushSize]
  omega

private theorem lowCost (T U V : Tree 1) :
    cost (StarTypes.low B T U V) = T.n+U.n+V.n+2*(B).n+2 := by
  change T.n+(fork B U).n+(fork B V).n = _
  rw [GuardPair.forkSize,GuardPair.forkSize]
  omega

private theorem rawCost (W U V : Tree 1) :
    cost ![U,V,fork Z W] = W.n+U.n+V.n+(Z).n+1 := by
  change U.n+V.n+(fork Z W).n = _
  rw [GuardPair.forkSize]
  omega

theorem Image.bound {n : Nat} (kit : Kit r L P Q c) (hr : 5 ≤ r)
    (budget : (r+1)*(full (r+1) 6).n + 2 ≤ n) (a : Image r C L c x p) :
    cost p ≤ n*cost x+n := by
  obtain ⟨fit,small,s,t⟩ := fee hr budget
  have l := Nat.le_mul_of_pos_left (cost x) (by omega : 0 < n)
  cases a with
  | low g _ =>
    rw [lowCost]
    have := g.price
    omega
  | coded g h u v =>
    have o := rowBound kit fit small (avoid kit h u v)
    exact o.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (TrioNext.mono g.2)) _)
  | raw g _ _ _ _ _ _ =>
    rw [rawCost]
    have := g.price
    omega

theorem Image.legal (kit : Kit r L P Q c) (hr : 1 ≤ r)
    (a : Image r C L c x p) (ok : Three x) : Three p := by
  have big : 3 ≤ (A).n := by rw [RayShape.bushSize]; omega
  cases a with
  | @low T U V g _ =>
    have small : Three ![T,U,V] := by
      obtain ⟨f,inj,h⟩ := g.1
      intro i
      obtain ⟨k,rfl⟩ := Finite.surjective_of_injective inj i
      exact (ok k).trans (ProfileTrees.mono (h k))
    intro i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact small 0
    · exact GuardPair.forkBig _ _
    exact GuardPair.forkBig _ _
  | coded _ h u v =>
    intro i
    exact big.trans (ProfileTrees.mono (kit.large (avoid kit h u v i) 0))
  | raw _ h g _ _ _ _ =>
    intro i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact big.trans (ProfileTrees.mono h)
    · exact big.trans (ProfileTrees.mono g)
    exact GuardPair.forkBig _ _

private theorem pay (d r : Nat) (eq : r+1 = d)
    (funds : d*(full d (2*3)).n+2 ≤ copies) :
    (r+1)*(full (r+1) 6).n+2 ≤ copies := by
  rw [eq,show 6 = 2*3 by decide]
  exact funds

theorem code (kit : Kit (leaves-1) L P Q c) (fit : E C (full leaves 2)) :
    PrefixReplay.Code ![bush leaves,C,L] (Good (leaves-1) C P Q) (Image (leaves-1) C L c) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x a b
    exact choose (r:=leaves-1) a b
  · intro x p g
    exact g.bound kit (by decide) (pay leaves (leaves-1) rfl MixedDelay.cap)
  · intro x p g
    exact g.legal kit (by decide)
  · intro x p y g
    exact g.separate kit fit
  intro x p y q i j g
  exact g.reflect kit fit

#print axioms rowBound
#print axioms fee
#print axioms Image.bound
#print axioms Image.legal
#print axioms code
end TreeThree.SevenTarget
end
