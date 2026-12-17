import FundingOpening
import FundingTail

namespace Funding
open FundingShapes FundingTail GlobalExchange TreeResearch

theorem witness : ∃ xs : List (TreeResearch.Tree 2), TreeLegal 2 xs ∧
    StandardTree.Permit hasB xs ∧ 2+xs.length=3+CombReplay.tower 250 := by
  obtain ⟨paths,okPaths,nPaths,fromPaths⟩ := FundingPaths.schedule
  obtain ⟨tail,okTail,nTail,fromTail⟩ := FundingTail.history
  have six := FundingOpening.length
  have afterPrefix : TreeLegal (2+FundingOpening.pref.length) paths := by simpa [six] using okPaths
  have prefixPaths := DecimalExchange.join FundingOpening.legal afterPrefix (by
    intro T ht P hp
    obtain ⟨a,b,rfl⟩ := fromPaths P hp
    exact FundingOpening.avoidsMarked ht a b)
  let head := FundingOpening.pref++paths
  have lengthHead : head.length=253 := by simp [head,six,nPaths]
  have fits : TreeLegal (2+head.length) tail := by simpa [lengthHead] using okTail
  have whole := DecimalExchange.join prefixPaths fits (by
    intro T ht U hu
    obtain ⟨x,rfl⟩ := fromTail U hu
    rcases List.mem_append.mp ht with h|h
    · exact FundingOpening.avoidsWrap h (source x)
    · obtain ⟨a,b,rfl⟩ := fromPaths T h
      exact FundingPaths.markedVsWrap a b (source x))
  refine ⟨head++tail,whole,?_,by simp only [List.length_append,lengthHead]; omega⟩
  intro T ht
  rcases List.mem_append.mp ht with h|h
  · rcases List.mem_append.mp h with pre|path
    · exact FundingOpening.containsB pre
    · obtain ⟨a,b,rfl⟩ := fromPaths T path
      exact FundingPaths.markedContains a b
  · obtain ⟨x,rfl⟩ := fromTail T h; exact markedRoot _

theorem funded : CombReplay.tower 250+3≤W := by
  obtain ⟨xs,valid,covers,len⟩ := witness
  have maxLen := (peakSpec 2 hasB).2 xs valid covers
  unfold W; omega

theorem start {w : Nat} (front : StandardTree.TREE 3+1=w+peak w TerminalAssembly.AtMostTwo) :
    CombReplay.tower 250≤w := by
  have enough := funded
  have dominates := startDominates _ front
  omega

theorem decimal {w : Nat} (sharp : ControlledTriple.AntichainBound)
    (front : StandardTree.TREE 3+1=w+peak w TerminalAssembly.AtMostTwo)
    (exchange : TerminalAssembly.FinalExchange w) : StandardTree.TREE 3%10=3 :=
  TerminalAssembly.decimalFromReductions sharp (start front) front exchange
#print axioms witness
#print axioms funded
#print axioms decimal
end Funding
