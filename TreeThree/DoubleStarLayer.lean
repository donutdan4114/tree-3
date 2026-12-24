import TreeThree.SecondThird
import TreeThree.DoubleStar

/-! Exact membership tests on two consecutive layers of the growing game.
The input triples in these tests are fixed, independent of the optimum. -/
namespace TreeThree.DoubleStar
open QuadPhase (Trio Match cost)
open TrioMore (Three)
open TrioNext (Opt)
open StarWarm (leaves)
open MixOrder (Both)
open Profile (Present)
variable {x y z w u : Trio} {xs : List Trio}

private theorem misses (h : Both u x) : (¬ Match u w) ↔ ¬ Match x w :=
  not_congr ⟨TrioNext.law.trans h.2,TrioNext.law.trans h.1⟩

theorem layerTwo (opt : Opt Trio.initial Three (x::y::xs)) (p : Three w)
    (c : cost w = Trio.initial+2) :
    Present Match (x::y::xs) w ↔ ¬ Match StarChoice.candidate w ∧ ¬ Match (TwoRows.row false) w := by
  rw [Second.selected opt p c,misses (StarOpening.first opt),misses (JointForce.second opt)]

theorem layerThree (opt : Opt Trio.initial Three (x::y::z::xs)) (p : Three w)
    (c : cost w = Trio.initial+3) :
    Present Match (x::y::z::xs) w ↔ ¬ Match StarChoice.candidate w ∧
    ¬ Match (TwoRows.row false) w ∧ ¬ Match (JointForce.thirdRow (leaves-1) false) w := by
  have hz : Both z (JointForce.thirdRow (leaves-1) false) := third rfl opt
  rw [Second.selectedThird opt p c,misses (StarOpening.first opt),
    misses (JointForce.second opt),misses hz]

#print axioms layerTwo
#print axioms layerThree
end TreeThree.DoubleStar
