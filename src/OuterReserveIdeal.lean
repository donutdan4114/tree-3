import OuterReserveObstruction
import NativeChartExtraction
import MarkedPruning

namespace OuterReserveIdeal
open OuterReserveObstruction
open StandardTree NativeChildren BinarySpine
open NativeComb (Mono leaf)
open NativeBranches (real)
open BinaryNative (top star)
open ChartBranches
open NativeChartExtraction
open TreeResearch
open CombLevels (Full)
open FinalLines (E)
open GlobalExchange (peak peakSpec)

theorem unary (a : Mono) : NativeComb.push false a=MarkerRank.unary a := by
  unfold NativeComb.push MarkerRank.unary
  congr 1; funext i; change Fin 1 at i
  have h : i=(0 : Fin 1) := Subsingleton.elim _ _; subst i; rfl

theorem forkList (a : Mono) : listGraft [a,leaf]=NativeComb.push true a := by
  unfold listGraft NativeComb.push; congr 1; funext i; change Fin 2 at i
  have b := i.isLt
  rcases (show i=0 ∨ i=1 from by
    by_cases h : i.val=0
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by change i.val=1; omega))) with rfl|rfl <;> rfl

theorem binaryCase {p : TreePoint} {i j : Branch p}
    (ne : i≠j) (cover : ∀ k : Branch p, k=i ∨ k=j)
    {a : Mono} (active : Iso (pointAt p i) (top (real a)))
    (end_ : (branches (pointAt p j)).length=0) :
    Iso p (top (real (NativeComb.push true a))) := by
  rw [←forkList]
  apply graftIso p [i,j] [a,leaf] rfl (by simp [ne]) (fun k => by simpa using cover k)
  intro ix; change Fin 2 at ix
  have b := ix.isLt
  rcases (show ix=0 ∨ ix=1 from by
    by_cases h : ix.val=0
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by change ix.val=1; omega))) with rfl|rfl
  · exact active
  · exact ⟨leafOut _ end_,leafIn _⟩

/-- An arbitrary finite monochrome descendant region avoiding both
obstructions has a complete spine word, with embeddings in both directions. -/
theorem word (p : TreePoint) (ok : Clean p) :
    ∃ w : List Bool, Iso p (top (real (NativeComb.tree w))) := by
  have branchCap := BinaryClassification.atRoot p ((BinaryNative.binaryIff p).mpr ok.1)
  cases bs : branches p with
  | nil => exact ⟨[],leafOut _ (by simp [bs]),leafIn p⟩
  | cons i r =>
    cases r with
    | nil =>
      obtain ⟨w,I⟩ := word (pointAt p i) (childClean ok i)
      refine ⟨false::w,?_⟩
      change Iso p (top (real (NativeComb.push false (NativeComb.tree w))))
      rw [unary]; exact unaryIso _ bs I
    | cons j rest =>
      have emp : rest=[] := by
        apply List.length_eq_zero_iff.mp
        rw [bs] at branchCap; simp only [List.length_cons] at branchCap; omega
      subst rest
      have nd := branchesNodup p
      have ne : i≠j := by simpa [bs] using nd
      have covers (k : Branch p) : k=i ∨ k=j := by simpa [bs] using inBranches p k
      rcases thin ok i j ne with first | second
      · obtain ⟨w,I⟩ := word (pointAt p j) (childClean ok j)
        exact ⟨true::w,binaryCase ne.symm (fun k => (covers k).symm) I first⟩
      · obtain ⟨w,I⟩ := word (pointAt p i) (childClean ok i)
        exact ⟨true::w,binaryCase ne covers I second⟩
termination_by mass p
decreasing_by all_goals exact smaller ..

theorem fullIff (T : Tree 1) : Full T ↔ Clean (top T) := by
  refine ⟨fullClean,?_⟩
  intro h
  obtain ⟨w,iso⟩ := word (top T) h
  obtain ⟨a,b⟩ := iso
  apply (CombLevels.allWords T).mpr
  exact ⟨w,by simpa only [NativeChildren.full] using isoMass ⟨a,b⟩,BinaryNative.whole.mp a,BinaryNative.whole.mp b⟩

theorem downward (T U : Tree 1) (emb : E T U) (in_ : Full U) : Full T := by
  have clean := fullClean in_
  have sub := BinaryNative.whole.mpr emb
  exact (fullIff T).mpr ⟨fun a => clean.1 (NativeGraft.comp a sub),fun b => clean.2 (NativeGraft.comp b sub)⟩

theorem smallObstruction {T : Tree 1} (away : ¬Full T) :
    ∃ P : Tree 1, P.n≤5 ∧ ¬Full P ∧ E P T := by
  classical
  have h := fun clean => away ((fullIff T).mpr clean)
  by_cases s : Below (top star) (top T)
  · exact ⟨star,by decide +kernel,fun f => (fullClean f).1 (NativeGraft.identity _),BinaryNative.whole.mp s⟩
  · have fork : Below (top forkEdges) (top T) := Classical.byContradiction fun hn => h ⟨s,hn⟩
    exact ⟨forkEdges,by decide +kernel,fun f => (fullClean f).2 (NativeGraft.identity _),BinaryNative.whole.mp fork⟩

def Pool (pre : List (Tree 1)) (T : Tree 1) := ¬Full T ∧ ∀ S∈pre, ¬E S T

theorem oversize {pre : List (Tree 1)} {v : Nat} {T : Tree 1} (fits : 5≤v)
    (huge : v<T.n) (out : ¬Full T) (live : ∀ S∈pre, ¬E S T) :
    v-4≤peak v (Pool pre) := by
  obtain ⟨P,small,away,⟨sub⟩⟩ := smallObstruction out
  obtain ⟨xs,ok,len,allow⟩ := MarkedPruning.reserve sub v (by omega) (by omega)
  have bound := (peakSpec v (Pool pre)).2 xs ok (by
    intro x hx
    obtain ⟨_,a,⟨b⟩⟩ := allow x hx
    exact ⟨fun h => away (downward _ _ a h),fun S hs ⟨e⟩ => live _ hs ⟨b.comp e⟩⟩)
  omega

#print axioms fullIff
#print axioms oversize
end OuterReserveIdeal
