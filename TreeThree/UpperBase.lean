import TreeThree.JointPack

/-! The price includes both fixed arms. The packed tree must branch
at the root so that comparisons strip arbitrary unary padding. -/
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

structure Upper (k : Nat) (M : Tree 1) (I : Trio → Tree 1 → Prop) : Prop where
  choose : ∀ {x W T V}, Both x ![W,T,V] → E (B k) W → ¬ E (J k) W →
    ¬ E (B k) T → ¬ E (B k) V → ¬ E M T → ¬ E M V → ∃ L, I x L
  box : ∀ {x L}, I x L → Box k L
  price : ∀ {x L}, I x L → cost (output k L) ≤ MixedDelay.copies * cost x + MixedDelay.copies
  branch : ∀ {x L T}, I x L → E L (up T) → E L T
  back : ∀ {x L y U}, I x L → I y U → E L U → Match x y

end TreeThree.JointPack
end
