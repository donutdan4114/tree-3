import TreeThree.SlotReplay

/-! Shared requirements for replacing the beginning through a blocker,
given the first two moves and a protected play. -/
noncomputable section
namespace TreeThree.JointWarm
open TreeResearch
open ProfileTrees (E)
open StarWarm (A B J)
open QuadPhase (Trio Match cost)
open TrioMore (Three)

def Good (k : Nat) (x : Trio) := StarSpare.High (A k) x ∧ (StarTypes.Two (B k) x ∨
  ((∀ i, E (B k) (x i) ∨ E (J k) (x i)) ∧
  ((∀ i, E (J k) (x i)) ∨ ∃ i, E (B k) (x i) ∧ (B k).n < (x i).n)))

structure CodeWith (k : Nat) (P : Tree 1) (u : Trio) (I : Trio → Trio → Prop) : Prop where
  choose : ∀ x, ¬ Match ![B k,B k,A k] x → ¬ Match ![P,J k,J k] x →
    ¬ Match u x → ∃ p, I x p
  price : ∀ {x p}, I x p → cost p ≤ cost x + 20*(3*k+8)
  legal : ∀ {x p}, I x p → Three x → Three p
  separate : ∀ {x p y}, I x p → Good k y → ¬ Match y p
  reflect : ∀ {x p y q}, I x p → I y q → Match p q → Match x y

end TreeThree.JointWarm
end
