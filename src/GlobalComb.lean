import GlobalDimension
import FramePruneNative
namespace GlobalComb
set_option exponentiation.threshold 1200
open TreeResearch StandardTree GlobalExchange FinalLines CombLevels

/-- The dimension bound applies to each actual survivor after the first comb
of a longest unrestricted one-colour history. -/
theorem dimension {s : Nat} {pre rest : List (Tree 1)} {cut T : Tree 1}
    (play : TreeLegal s (pre++cut::rest)) (optimal : (pre++cut::rest).length=peak s (fun _ : Tree 1 => True))
    (large : 2^999≤s) (comb : Full cut) (first : ∀ Z∈pre, ¬Full Z) (ht : T∈rest) :
    (high (4*(s+pre.length)+256) (NativeChartTheorem.slots T)).length≤OuterAbsorption.cutWidth cut := by
  apply Nat.le_of_not_gt
  intro many
  obtain ⟨X,eq,valid,Z,hZ,z,_,hit⟩ := GlobalDimension.conflictInHistory play optimal large comb first ht many
  obtain ⟨iso,wf⟩ := NativeChartExtraction.describes (BinaryNative.top T)
  have wfX : NativeCharts.WellFormed (MarkedSelection.erase X) := eq ▸ wf
  have sub := FramePruneNative.extraction (s+pre.length) (DoubleMarksParameters.values z) X valid wfX
  rw [eq] at sub
  have meets := comp hit (comp ((NativeBranches.exact ..).mp sub) (BinaryNative.whole.mp iso.2))
  exact (splitLegal play).2.2 Z hZ T (List.mem_cons_of_mem _ ht) meets

theorem affordable (s : Nat) (large : 2^999≤s) : Affordable s (fun _ : Tree 1 => True) Full := by
  intro pre cut rest play _ optimal first comb
  have big : 4096≤s+pre.length := Nat.le_trans (OuterHistory.startBig large) (Nat.le_add_right ..)
  obtain ⟨kcap,dcap⟩ := NativeChartTheorem.budget big
  exact OuterAbsorption.affordableAt rfl play optimal first comb big (NativeChartTheorem.charts play optimal large comb)
    kcap dcap (fun T ht => dimension play optimal large comb first ht)

theorem exchange (s : Nat) (large : 2^999≤s) : peak s (fun _ : Tree 1 => True)=
    peak s OuterAbsorption.Noncomb+peak (s+peak s OuterAbsorption.Noncomb) Full :=
  OuterAbsorption.globalAt s (affordable s large)

theorem front : StandardTree.TREE 3+1=OuterAbsorption.w+peak OuterAbsorption.w TerminalAssembly.AtMostTwo :=
  OuterAbsorption.front (affordable _ (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 999≤1000))
    OuterHistory.funded))

#print axioms dimension
#print axioms exchange
#print axioms front
end GlobalComb
