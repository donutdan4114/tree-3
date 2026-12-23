import TreeThree.BlueOnly
import TreeThree.LeafLoss

/-! The unconditional seventh move and both complete continuations
from turn eight. The two choices of fourth move still compete. -/
namespace TreeThree.Seventh
open TreeResearch
open Small (Bi E hit)
open SevenClocks (value triple Wins play)
open DGoal (F L)
open EJPrelude (M blocker)
open Fifth (chain5 stars5)
open SixClass (Row double)
open Seven (leaves permit)
open MultiOrder (W Only paint)
open OpeningLift (wide anyTree)
open BinarySplit (v)
open Phase (Best Divided)
open FriedmanOrderBridge (TREE)
open BlueOnly (two left right)

variable {p Y : Bi} {z : FundingShapes.Bi} {xs : List Bi}

theorem gaps : BlueOnly.Gaps := fun h => LeafLoss.both h

theorem margin (h : Row p Y z) :
    5 + value hit p Y z 0 1 ≤ value hit p Y z 0 0 ∧
    2 + value hit p Y z 1 1 ≤ value hit p Y z 0 0 := by
  rw [←BlueOnly.blue gaps h]
  exact gaps h

theorem exactResidual (h : Row p Y z) :
    DFour.residual p = 3 + value hit p Y z 0 0 := BlueOnly.exactResidual gaps h

theorem seventh (h : Row p Y z) (opt : Best 7 (SixClass.allowed hit p Y (double z)) xs) :
    ∃ X tail, xs = X::tail ∧ E X (leaves z 0 0) ∧ E (leaves z 0 0) X ∧
      Best 8 (permit hit p Y z 0 0) tail := BlueOnly.seventh gaps h opt

theorem three {xs : List (Tree 3)} (legal : TreeLegal 1 xs) (opt : xs.length = TREE 3) :
    ∃ (first : Tree 3) (d : Fin 3) (ys : List Bi) (a : Fin 2)
      (p : List Bi) (rest : List (Tree 1)),
      xs = first :: ys.map (OpeningEquivalence.includeTree d) ∧ first.n = 1 ∧ Only d first ∧
      ys.map (paint a 1) = p ++ rest.map (MultiOrder.mono 1) ∧
      BlueOnly.Starts p ∧ Divided 0 p rest := BlueOnly.three gaps legal opt

theorem wins (h : Row p Y z) : Wins p Y z 0 0 ↔ DFour.Wins p := BlueOnly.wins gaps h

theorem attained (h : Row p Y z) (c : Fin 3) :
    DFour.Wins p ↔ ∃ tail, TreeLegal 1 (play c p Y z 0 0 tail) ∧
      (play c p Y z 0 0 tail).length = TREE 3 := BlueOnly.attained gaps h c

theorem endpoints :
    W 0 = 8 + two hit ∧
    v 0 = 8 + two (wide 0) ∧
    TREEn.u 0 = 8 + two (Front.allow 0) ∧
    TREEn.w 0 = 8 + two (Collapse.external 0) ∧
    TREE 3 = 7 + two anyTree := BlueOnly.endpoints gaps

theorem tree : TREE 3 = 7 + max (value anyTree F chain5 (M 2) 0 0)
    (value anyTree L stars5 blocker 0 0) := BlueOnly.tree gaps

theorem strict (h : Row p Y z) (i : Fin 2) :
    7 + value anyTree p Y z i 1 < TREE 3 := BlueOnly.strict gaps h i

theorem compare :
    (left hit ≤ right hit ↔ left anyTree ≤ right anyTree) ∧
    (right hit ≤ left hit ↔ right anyTree ≤ left anyTree) := BlueOnly.compare gaps

theorem tie : left hit = right hit ↔ left anyTree = right anyTree := BlueOnly.tie gaps

#print axioms gaps
#print axioms margin
#print axioms three
#print axioms attained
#print axioms endpoints
#print axioms tree
#print axioms strict
#print axioms compare
#print axioms tie
end TreeThree.Seventh
