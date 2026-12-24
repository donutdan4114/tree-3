import TreeThree.SevenList
import TreeThree.UnaryCube
import TreeThree.UnaryWarm

/-! Remove the three unary extensions from the seven-entry list. -/
noncomputable section
namespace TreeThree.SixList
open TreeResearch
open RayShape (bush up)
open StarWarm (leaves)
open QuadPhase (Trio Match cost)
open PrefixReplay (Delayed)
open TrioMore (Three)
open TrioNext (Opt)
open MixOrder (Both)
variable {x y : Trio} {xs : List Trio}

local notation "X" => (up (bush leaves))

theorem delayed : Delayed ![X,X,X] := UnaryCube.code.early UnaryWarm.actual

private theorem cube : Match (SevenList.row (.inl 0)) ![X,X,X] := by
  refine ⟨id,Function.injective_id,?_⟩
  intro i
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;>
    exact ProfileTrees.law.refl _

theorem forced (opt : Opt Trio.initial Three xs) (ok : Three x)
    (into : Match x ![X,X,X]) :
    Profile.Present Match (xs.drop (StarDelay.cut Trio.initial)) x := by
  apply delayed.forced opt _ ok into
  have price (T : Tree 1) : cost ![T,T,T] = T.n+T.n+T.n := rfl
  rw [price,RayShape.upSize,RayShape.bushSize]
  have := (StarDelay.room (by decide : 4 ≤ Trio.initial) le_rfl).1
  have e : 1+(leaves+1)+(1+(leaves+1))+(1+(leaves+1)) = Trio.initial+1 := by decide
  omega

abbrev Index := Fin 4 ⊕ Fin 2

def row (r : Index) : Trio := SevenList.row (Sum.map Fin.succ id r)

theorem six : Fintype.card Index = 6 := by simp [Index]

theorem rowCost (r : Index) : cost (row r) = Trio.initial+1 := SevenList.rowCost _

theorem second (opt : Opt Trio.initial Three (y::x::xs)) :
    ∃ r, Both x (row r) := by
  obtain ⟨i,h⟩ := SevenList.second opt
  cases i with
  | inr i => exact ⟨.inr i,h⟩
  | inl i =>
    cases i using Fin.cases with
    | zero => exact (delayed.second opt (TrioNext.law.trans h.1 cube)).elim
    | succ i => exact ⟨.inl i,h⟩

open GlobalExchange FundingShapes
open FriedmanOrderBridge (TREE)
open StarBridge (Same image)
open StarChoice (candidate)
open Shift (Payload)

theorem uppercase {moves : List (Tree 3)} (legal : TreeLegal 1 moves)
    (opt : moves.length = TREE 3) :
    ∃ (d : Fin 3) (a : Fin 2) (w : Bi) (T U : Tree 3) (r : Index), Payload w ∧
      moves[844424930131971]? = some T ∧ Same (image d a w candidate) T ∧
      moves[844424930131972]? = some U ∧ U.n = 844424930131973 ∧
      Same (image d a w (row r)) U :=
  SevenList.transferList row rowCost second legal opt

#print axioms delayed
#print axioms forced
#print axioms six
#print axioms rowCost
#print axioms second
#print axioms uppercase
end TreeThree.SixList
end
