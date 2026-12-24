import TreeThree.WeakCombTwo

/-! After the ternary star and the two equal edges, any first
comb at allowance six yields an endpoint below the Giroux play. -/
namespace TreeThree.WeakComb
open TreeResearch
open NativeBranches (Enters real constructorLaw graft)
open NativeComb (Mono leaf compose ident leafAt)
open CompilerMarkers (pair pairLaw pairKids marker sizePair embSize enterChild)
open MarkerRank (stem unary stemSize intoStem positive)
open BinaryBudget (BinaryCode)
open GreenStem (path branch code double Run)
open WeakTree
variable {X Y Z W A D : Mono} {a b c d e f i j k t : Nat} {xs : List Mono}

theorem bound (ok : Run 6 xs) (bin : ∀ X ∈ xs, BinaryCode X)
    (ban : ∀ X ∈ xs, ¬ Enters (branch 0 1 1) X) : 6+xs.length < 844424930131964 := by
  cases xs with
  | nil => decide
  | cons X xs =>
    have all (Y) (m : Y ∈ X::xs) := parse (bin Y m) (ban Y m)
    have rest (Y) (m : Y ∈ xs) := all Y (.tail _ m)
    have first := ok.1
    rw [List.length_cons,show 6+(xs.length+1)=7+xs.length by omega]
    rcases all X (.head _) with ⟨x,g⟩|e
    · have fit := (treeSize x).symm.le.trans (g.size.le.trans first)
      have no (Y) (m : Y ∈ xs) : ¬ Enters (tree x) Y :=
        fun e => ok.2.1 Y m (compose g.2 e)
      cases x with
      | p a =>
        rw [fee] at fit
        exact WeakShortPath.six ok.2.2 (fun Y m => bin Y (.tail _ m))
          (fun Y m e => no Y m (compose (monoPath (by omega)) e))
      | o a b =>
        rw [fee] at fit
        have h : a+b ≤ 3 := by omega
        obtain ⟨ys,leg,len,miss⟩ := oneSmall h ok.2.2 rest no
        rw [←len]
        exact afterOne h leg miss
      | t a b c =>
        rw [fee] at fit
        have h : a+b+c ≤ 1 := by omega
        obtain ⟨ys,leg,len,miss⟩ := twoSmall h ok.2.2 rest no
        rw [←len]
        exact afterTwo h leg miss
      | r => rw [fee] at fit; omega
    have : 9 ≤ 6 := (embSize e).trans first
    contradiction

theorem comb (ok : Run 4 (marker 3 1::branch 0 1 1::xs)) :
    6+xs.length < 844424930131964 :=
  bound ok.2.2.2.2 (fun X m => ok.2.1 X (.tail _ m)) ok.2.2.2.1

#print axioms bound
#print axioms comb
end TreeThree.WeakComb
