import TreeThree.MarkedNextPair
import TreeThree.SimplePhase
import TreeThree.OpenFormula

/-! Evaluate the entire continuation after the last marked move
with two or more arms in terms of two copies of one function. -/
namespace TreeThree.SharedFinish
open TreeResearch NativeBranches FundingShapes
open GlobalExchange (peak peakSpec)
open MarkedNext (Complex Simple wideValid)
open DGoal (Safe)
open FriedmanOrderBridge (TREE)
open T5Wide (Open)
open T5 (frame)
variable {p Y : Small.Bi} {w : Bi} {t : Nat}

noncomputable def next (s : Nat) := s + peak s Safe
noncomputable def pureEnd (s : Nat) := s + peak s (fun _ : TreeResearch.Tree 1 => True)
noncomputable def run (s : Nat) := pureEnd (next s)
noncomputable def input (p Y : Small.Bi) (w : Bi) := 5 + peak 10 (Complex p Y w)

theorem three (r : Shift.Order p Y w) : 3 ≤ peak 10 (Complex p Y w) := by
  let f (n : Nat) := real (frame (unary B w) (Greens.gs n))
  have good (n : Nat) (h : 3 ≤ n) : Complex p Y w (f n) :=
    (wideValid (xs:=Greens.gs n) r (fun _ => Eight.green) h).1
  have a : (f 5).n = 10 := by
    change (frame (unary B w) (Greens.gs 5)).nodes.length = _
    rw [T5.frameSize r.payload.size]
    rfl
  have b : (f 4).n = 9 := by
    change (frame (unary B w) (Greens.gs 4)).nodes.length = _
    rw [T5.frameSize r.payload.size]
    rfl
  have c := MarkedNext.threeSize r.payload
  change (f 3).n = 8 at c
  have play : TreeLegal 10 [f 5,f 4,f 3] := by
    refine ⟨a.le,?_,by omega,?_,by omega,by simp,trivial⟩
    · intro U m e
      have := ProfileTrees.mono e
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl <;> omega
    intro U m e
    obtain rfl := List.mem_singleton.mp m
    have := ProfileTrees.mono e
    omega
  apply (peakSpec ..).2 _ play
  intro U m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl <;> apply good <;> decide

theorem openRun (h : 8 ≤ t) : t + peak t Open = run t := by
  rw [OpenFormula.split h,←Nat.add_assoc]
  rfl

theorem marked (r : Shift.Order p Y w) :
    10 + Twin.marked p Y w 10 = run (input p Y w) + 7 := by
  have l := three r
  have h : 8 ≤ input p Y w := by unfold input; omega
  have a := SimplePhase.exactAll r (input p Y w)
  have eq : 10 + peak 10 (Complex p Y w) = input p Y w + 5 := by unfold input; omega
  rw [MarkedNext.split r (Nat.le_refl 10),eq,a,←openRun h]
  omega

theorem formula (r : Shift.Order p Y w) :
    TREE 3 = run (run (input p Y w) + 7) - 1 := by
  rw [Twin.formula r,marked r]
  rfl

theorem strict {s t : Nat} (h : s < t) : run s < run t := by
  have g : next s < next t := Nat.add_lt_add_of_lt_of_le h (FundingTail.peakMono _ h.le)
  exact Nat.add_lt_add_of_lt_of_le g (FundingTail.peakMono _ g.le)

theorem same (r : Shift.Order p Y w)
    {q Z : Small.Bi} {v : Bi} (s : Shift.Order q Z v) :
    peak 10 (Complex p Y w) = peak 10 (Complex q Z v) := by
  have a := marked r
  have b := marked s
  have eq : Twin.marked p Y w 10 = Twin.marked q Z v 10 := TwinRows.outside r s _
  have h : input p Y w = input q Z v := by
    rcases lt_trichotomy (input p Y w) (input q Z v) with l|e|g
    · have := strict l
      omega
    · exact e
    have := strict g
    omega
  exact Nat.add_left_cancel h

#print axioms formula
#print axioms same
end TreeThree.SharedFinish
