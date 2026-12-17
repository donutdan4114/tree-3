import OuterReserve
import ChartBranches

namespace OuterReserveObstruction
open NativeComb NativeBranches CompilerMarkers
open SortedFans (edgeTree)
open StandardTree BinarySpine NativeChildren
open BinaryNative (top star)
open NativeGraft (comp)
open ChartBranches

def doubleEdge := pair edgeTree edgeTree
noncomputable def forkEdges := real doubleEdge

theorem starSize : star.n=4 := rfl
theorem doubleSize : forkEdges.n=5 := rfl

theorem avoidsStar (w : List Bool) : ¬Enters (marker 3 1) (NativeComb.tree w) := by
  induction w with
  | nil => intro e; have n := embSize e; exact (by decide : ¬4≤1) n
  | cons b w ih =>
    intro e
    have low : arity b<3 := by cases b <;> decide
    obtain ⟨i,hit⟩ := (smallConstructor (arms b (NativeComb.tree w)) low 0).mp e
    unfold arms at hit; split at hit
    · exact ih hit
    · exact (by decide : ¬4≤1) (embSize hit)

theorem avoidsFork (w : List Bool) : ¬Enters doubleEdge (NativeComb.tree w) := by
  have tiny : ¬Enters doubleEdge leaf := fun e => (by decide : ¬5≤1) (embSize e)
  have single : ¬Enters edgeTree leaf := fun e => (by decide : ¬2≤1) (embSize e)
  induction w with
  | nil => exact tiny
  | cons b w ih =>
    intro e
    cases b with
    | false =>
      obtain ⟨i,down⟩ := forcedDive 0 0 (pairKids edgeTree edgeTree)
        (arms false (NativeComb.tree w)) (by decide) e
      unfold arms at down; split at down
      · exact ih down
      · exact tiny down
    | true =>
      change Enters (pair edgeTree edgeTree) (pair (NativeComb.tree w) leaf) at e
      rcases (pairLaw ..).mp e with a|a|a|a
      · exact single a.2
      · exact single a.1
      · exact ih a
      · exact tiny a

def Clean (p : TreePoint) := ¬Below (top star) p ∧ ¬Below (top forkEdges) p

theorem childClean {p : TreePoint} (clean : Clean p) (i : StandardTree.Branch p) :
    Clean (pointAt p i) :=
  ⟨fun inner => clean.1 (comp inner (region p i.val i.property.1)),
   fun inner => clean.2 (comp inner (region p i.val i.property.1))⟩

theorem thin {p : TreePoint} (clean : Clean p) (i j : StandardTree.Branch p) (ne : i≠j) :
    (branches (pointAt p i)).length=0 ∨ (branches (pointAt p j)).length=0 := by
  classical
  apply Classical.byContradiction; intro both
  have positiveI : 0<(branches (pointAt p i)).length := Nat.pos_of_ne_zero (fun eq => both (Or.inl eq))
  have positiveJ : 0<(branches (pointAt p j)).length := Nat.pos_of_ne_zero (fun eq => both (Or.inr eq))
  apply clean.2
  let choose (k : Fin 2) := if k.val=0 then i else j
  apply NativeGraft.assign (ks:=pairKids edgeTree edgeTree) (Subsingleton.elim _ _) choose
  · intro a b eq
    dsimp [choose] at eq
    have la := a.isLt; have lb := b.isLt; apply Fin.ext
    split at eq <;> split at eq <;> first | omega | exact (ne eq).elim | exact (ne eq.symm).elim
  · intro a; dsimp [choose,pairKids]
    split
    · exact edgesIn _ positiveI
    · exact edgesIn _ positiveJ

theorem fullClean {T : TreeResearch.Tree 1} (h : CombLevels.Full T) : Clean (top T) := by
  obtain ⟨w,_,⟨sub⟩,_⟩ := h
  refine ⟨?_,?_⟩
  · intro e
    obtain ⟨a⟩ := BinaryNative.whole.mp e
    exact avoidsStar (CombLevels.letters w) ((NativeBranches.exact ..).mpr ⟨sub.comp a⟩)
  · intro e
    obtain ⟨a⟩ := BinaryNative.whole.mp e
    exact avoidsFork (CombLevels.letters w) ((NativeBranches.exact ..).mpr ⟨sub.comp a⟩)

#print axioms fullClean
end OuterReserveObstruction
