import TreeThree.WeakExactBridge
import TreeThree.WeakFork
import TreeThree.WeakChild
import TreeThree.WeakQS
import TreeThree.WeakComb
import TreeThree.WeakStem
import TreeThree.WeakPaths

/-! The maximum for the unlabelled game with first allowance four.
All case counts use the first unused allowance. Subtract four at the end. -/
namespace TreeThree.WeakExact
open TreeResearch GlobalExchange
open NativeBranches (real Enters)
open NativeComb (Mono compose)
open CompilerMarkers (marker)
open BinaryBudget (BinaryCode)
open GreenStem (Run path branch double)
open WeakTree (tall left right)
open GoucherRuns (weak)
variable {xs : List Mono} {X Y : Mono}


theorem sharpLeft (ok : Run 7 xs) (bin : ∀ X ∈ xs, BinaryCode X)
    (ban : ∀ X ∈ xs, ¬ Enters tall X) (avoid : ∀ X ∈ xs, ¬ Enters left X) :
    7+xs.length ≤ 844424930131964 :=
  WeakPaths.three WeakStem.capped ok
    (fun X m => WeakTree.leftCase (bin X m) (ban X m) (avoid X m))

theorem sharpRight (ok : Run 7 xs) (bin : ∀ X ∈ xs, BinaryCode X)
    (ban : ∀ X ∈ xs, ¬ Enters tall X) (avoid : ∀ X ∈ xs, ¬ Enters right X) :
    7+xs.length ≤ 844424930131964 :=
  WeakPaths.withLine (fun _ => WeakLayers.five) ok
    (fun X m => WeakTree.rightCase (bin X m) (ban X m) (avoid X m))

theorem sharpDouble (ok : Run 6 xs) (bin : ∀ X ∈ xs, BinaryCode X)
    (avoid : ∀ X ∈ xs, ¬ Enters double X) :
    6+xs.length ≤ 844424930131964 :=
  WeakPaths.one WeakStem.unrestricted ok (fun X m => WeakTree.doubleCase (bin X m) (avoid X m))

theorem sixth (ok : Run 6 xs) (bin : ∀ X ∈ xs, BinaryCode X)
    (ban : ∀ X ∈ xs, ¬ Enters tall X) : 6+xs.length ≤ 844424930131964 := by
  cases xs with
  | nil => decide
  | cons X xs =>
    have play : Run 7 xs := ok.2.2
    have b (Y) (m : Y ∈ xs) := bin Y (.tail X m)
    have a (Y) (m : Y ∈ xs) := ban Y (.tail X m)
    have miss {Z} (e : Enters X Z) (Y) (m : Y ∈ xs) : ¬Enters Z Y :=
      fun h => ok.2.1 Y m (compose e h)
    rw [List.length_cons,show 6+(xs.length+1)=7+xs.length by omega]
    rcases WeakTree.sixth (bin _ (.head _)) (ban _ (.head _)) ok.1 with h|h|h|h|h|h|h
    · exact (WeakShortPath.six play b (miss h)).le
    · have larger := compose h (WeakTree.branchMono (d:=0) (e:=1) (f:=3)
        le_rfl (by decide) le_rfl)
      exact (WeakFork.second play (fun Y m => ⟨b Y m,a Y m,miss larger Y m⟩)).le
    · have larger := compose h (WeakTree.branchMono (d:=0) (e:=1) (f:=3)
        le_rfl le_rfl (by decide))
      exact (WeakFork.second play (fun Y m => ⟨b Y m,a Y m,miss larger Y m⟩)).le
    · exact (WeakChild.bound play (fun Y m => ⟨b Y m,a Y m,miss h Y m⟩)).le
    · exact (WeakQS.large play (fun Y m => ⟨b Y m,a Y m,miss h Y m⟩)).le
    · exact sharpLeft play b a (miss h)
    exact sharpRight play b a (miss h)

theorem fifth (ys : List Mono) (ok : Run 5 ys) (bin : ∀ X ∈ ys, BinaryCode X) :
    5+ys.length ≤ 844424930131964 := by
  cases ys with
  | nil => decide
  | cons X xs =>
    have play : Run 6 xs := ok.2.2
    have b (Y) (m : Y ∈ xs) := bin Y (.tail X m)
    have miss {Z} (e : Enters X Z) (Y) (m : Y ∈ xs) : ¬Enters Z Y :=
      fun h => ok.2.1 Y m (compose e h)
    rw [List.length_cons,show 5+(xs.length+1)=6+xs.length by omega]
    rcases WeakTree.fifth (bin _ (.head _)) ok.1 with h|h|h|h|h|h
    · exact (WeakShortPath.five play b (miss h)).le
    · exact (WeakFork.first play (fun Y m => ⟨b Y m,miss h Y m⟩)).le
    · exact (WeakComb.bound play b (miss h)).le
    · exact (WeakQS.small play (fun Y m => ⟨b Y m,miss h Y m⟩)).le
    · exact sixth play b (miss h)
    exact sharpDouble play b (miss h)

theorem upper {us : List (Tree 1)} (ok : TreeLegal 4 us) : us.length ≤ 844424930131960 :=
  reduce fifth ok

theorem value : weak 3 = 844424930131960 := by
  apply Nat.le_antisymm _ GreenStem.giroux
  obtain ⟨us,ok,_,len⟩ := (peakSpec 4 (fun _ : Tree 1 => True)).1
  exact Nat.le_trans len.ge (upper ok)

theorem maximum : (∃ us : List (Tree 1), TreeLegal 4 us ∧ us.length = 844424930131960) ∧
    ∀ us : List (Tree 1), TreeLegal 4 us → us.length ≤ 844424930131960 := by
  obtain ⟨us,ok,_,len⟩ := (peakSpec 4 (fun _ : Tree 1 => True)).1
  exact ⟨⟨us,ok,len.trans value⟩,fun _ => upper⟩

#print axioms upper
#print axioms value
#print axioms maximum
end TreeThree.WeakExact
