import TreeThree.SlotReplay
import TreeThree.ExtraDelay

/-! Only two of the six rows survive the two exchanges. Each has
two elongated stars. The remaining arm is elongated or upper. -/
noncomputable section
namespace TreeThree.TwoRows
open TreeResearch
open ProfileTrees (E)
open RayShape (bush up)
open StarWarm (leaves)
open QuadPhase (Trio Match cost)
open TrioMore (Three)
open TrioNext (Opt)
open MixOrder (Both)
open SixTests (Result question response)
variable {x y : Trio} {xs : List Trio}

def index (b : Bool) : SixList.Index := .inl (if b then 3 else 0)
def row (b : Bool) := SixList.row (index b)

theorem arms (b : Bool) : row b =
    ![if b then bush (leaves+1) else StarForms.Elong leaves,
      StarForms.Elong leaves, StarForms.Elong leaves] := by
  funext i
  cases b <;> rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;> rfl

theorem rowCost (b : Bool) : cost (row b) = Trio.initial+1 := SixList.rowCost _

theorem larger (i : Fin 2) : PrefixReplay.Delayed (SixList.row (.inr i)) := by
  have eq : SixList.row (.inr i) =
      ![bush leaves,StarList.arm leaves i.succ,bush (leaves+2)] := rfl
  rw [eq]
  apply Slot.both
  rcases (by decide : ∀ i : Fin 2, i=0 ∨ i=1) i with rfl|rfl
  · exact .inl rfl
  exact .inr rfl

theorem second (opt : Opt Trio.initial Three (x::y::xs)) :
    ∃ b, Both y (row b) := by
  obtain ⟨i,h⟩ := SixList.second opt
  cases i with
  | inr i => exact ((larger i).second opt h.1).elim
  | inl i =>
    rcases (by decide : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3) i with rfl|rfl|rfl|rfl
    · exact ⟨false,h⟩
    · exact (Extra.delayed.second opt (TrioNext.law.trans h.1 (Extra.two 0))).elim
    · exact (Extra.delayed.second opt (TrioNext.law.trans h.1 (Extra.two 1))).elim
    exact ⟨true,h⟩

theorem answers (opt : Opt Trio.initial Three (x::y::xs)) :
    Profile.Present Match (x::y::xs) (question 0) ∧
    Profile.Present Match (x::y::xs) (question 1) ∧
    (Profile.Present Match (x::y::xs) (question 2) ↔ Both y (row false)) ∧
    (Result (x::y::xs) 2 ↔ Both y (row true)) := by
  obtain ⟨b,h⟩ := second opt
  have a := response (r:=index b) opt h 0
  have c := response (r:=index b) opt h 1
  have d := response (r:=index b) opt h 2
  have zero : SixTests.answers (index b) 0 = false := by cases b <;> rfl
  have one : SixTests.answers (index b) 1 = false := by cases b <;> rfl
  have two : SixTests.answers (index b) 2 = b := by cases b <;> rfl
  rw [zero] at a
  rw [one] at c
  rw [two] at d
  refine ⟨Classical.byContradiction (fun e => Bool.false_ne_true (a.mp e)),
    Classical.byContradiction (fun e => Bool.false_ne_true (c.mp e)),⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro p
    cases b
    · exact h
    exact (d.mpr rfl p).elim
  · intro g
    exact Classical.byContradiction (fun e =>
      Bool.false_ne_true ((response (r:=index false) opt g 2).mp e))
  · intro m
    exact (d.mp m) ▸ h
  intro g
  exact (response (r:=index true) opt g 2).mpr rfl

open GlobalExchange FundingShapes
open FriedmanOrderBridge (TREE)
open StarBridge (Same image)
open StarChoice (candidate)
open Shift (Payload)

theorem uppercase {moves : List (Tree 3)} (legal : TreeLegal 1 moves)
    (opt : moves.length = TREE 3) :
    ∃ (d : Fin 3) (a : Fin 2) (w : Bi) (T U : Tree 3) (b : Bool), Payload w ∧
      moves[844424930131971]? = some T ∧ Same (image d a w candidate) T ∧
      moves[844424930131972]? = some U ∧ U.n = 844424930131973 ∧
      Same (image d a w (row b)) U :=
  SevenList.transferList row rowCost second legal opt

#print axioms arms
#print axioms rowCost
#print axioms larger
#print axioms second
#print axioms answers
#print axioms uppercase
end TreeThree.TwoRows
end
