import NativeChartTheorem
import OuterAbsorption
import MarkedPicking
import FramePruneMixed
import MarkedReflection
import DoubleMarksParameters
namespace GlobalDimension
set_option exponentiation.threshold 1200
open TreeResearch StandardTree GlobalExchange FinalLines NativeCharts MarkedSelection MarkedFrame
open CombLevels (Full high)
open NativeBranches (real Enters)
open BinaryNative (top)
open DoubleMarksParameters (values)

theorem increasing {z : ControlledTriple.Triple} (hz : SortedSupply.sorted z) :
    ∀ i j, i≤j → values z i≤values z j := by
  intro i j ij
  dsimp [values,SortedSupply.sorted] at *
  split <;> split <;> (repeat' split) <;> omega

theorem prunedHit {s : Nat} {pre rest : List (Tree 1)} {cut : Tree 1}
    (play : TreeLegal s (pre++cut::rest)) (optimal : (pre++cut::rest).length=peak s (fun _ : Tree 1 => True))
    (large : 2^999≤s) (comb : Full cut) (first : ∀ T∈pre, ¬Full T) (X : Pick)
    (perm : (labels X).Perm [0,1,2]) (bad : ¬Linear X) :
    ∃ T∈pre, ∃ z, SortedSupply.sorted z ∧ E T (real (model (values z) (FramePrune.prune X))) := by
  let v := s+pre.length
  let F := FramePrune.prune X
  have room : 2^999≤v := by dsimp [v]; omega
  have budgets := NativeChartTheorem.budget (OuterHistory.startBig room)
  have plen : (labels X).length=3 := perm.length_eq
  have marks := (FramePrune.doMarks X).trans perm
  have tiny : F.fixed≤32 := by have := FramePrune.charge X (by omega); dsimp [F]; omega
  have normal := FramePrune.doNormal X
  have ordered (z) (sz : SortedSupply.sorted z) : F.Ordered (values z) := FramePrune.doOrdered X _ (increasing sz)
  apply OuterHistory.excludesSupply (v:=v) (clock:=rfl) play optimal room first
    (NativeChartTheorem.charts play optimal large comb) budgets.1 budgets.2
    (fun z => real (model (values z) F))
  · exact fun z sz => DoubleMarksParameters.fits tiny marks (ordered z sz)
  · intro x y hx hy cmp
    apply DoubleMarksParameters.sortedReflection marks hx hy
    exact MarkedReflection.thresholds normal tiny (ordered x hx) (ordered y hy) ((NativeBranches.exact ..).mpr cmp)
  · intro z sz
    exact DoubleMarksWitness.noncomb (DoubleMarksParameters.positive sz) normal (FramePruneMixed.mixed bad)

theorem paid {s q} {pre : List (Tree q)} (h : TreeLegal s pre) : ∀T∈pre,T.n≤s+pre.length := by
  induction pre generalizing s with
  | nil => simp
  | cons X xs ih =>
    intro T mem
    rcases List.mem_cons.mp mem with rfl|inside
    · have a := h.1; simp only [List.length_cons]; omega
    · have a := ih h.2.2 _ inside; simp only [List.length_cons]; omega

/-- Every violating survivor yields a concrete marked chart and a bounded
member of the *actual* prefix that embeds into its truncated expansion. -/
theorem conflictInHistory {s : Nat} {pre rest : List (Tree 1)} {cut T : Tree 1}
    (play : TreeLegal s (pre++cut::rest)) (optimal : (pre++cut::rest).length=peak s (fun _ : Tree 1 => True))
    (large : 2^999≤s) (comb : Full cut) (first : ∀ Z∈pre, ¬Full Z) (ht : T∈rest)
    (many : OuterAbsorption.cutWidth cut<(high (4*(s+pre.length)+256) (NativeChartTheorem.slots T)).length) :
    ∃ X : Pick, erase X=NativeChartTheorem.form T ∧ Valid (4*(s+pre.length)+256) X ∧
      ∃ Z∈pre, ∃ z, SortedSupply.sorted z ∧
        E Z (real (build (OuterReserveSaturation.cap (s+pre.length) (expand (values z) (FramePrune.prune X))))) := by
  let v := s+pre.length
  let L := 4*v+256
  let F := NativeChartTheorem.form T
  obtain ⟨before,post,cross⟩ := splitLegal play
  obtain ⟨iso,wf⟩ := NativeChartExtraction.describes (top T)
  have cutRep := CombChart.viewRep comb
  have fee : CombLevels.weight (CombChart.view cut)≤v := cutRep.1 ▸ post.1
  have avoid : ¬E (CombLevels.tree (CombChart.view cut)) (real (build F)) := fun cmp =>
    post.2.1 T ht (comp cutRep.2.1 (comp cmp (BinaryNative.whole.mp iso.2)))
  have n : max 2 (CombLevels.forks (CombChart.view cut))<(MarkedLocations.hot L F).length := by
    rw [MarkedLocations.count]; exact many
  obtain ⟨p,hp,q,hq,z,hz,pq,pz,qz,bad⟩ := MarkedConflict.triple (by dsimp [L]; omega : v≤L) F wf _ fee avoid n
  obtain ⟨X,eq,ok,perm,mixed⟩ := MarkedPicking.selectThree hp hq hz pq pz qz bad
  obtain ⟨Z,hZ,z,sz,hit⟩ := prunedHit play optimal large comb first X perm mixed
  exact ⟨X,eq,ok,Z,hZ,z,sz,OuterReserveSaturation.native (paid before Z hZ) hit⟩

#print axioms conflictInHistory
end GlobalDimension
