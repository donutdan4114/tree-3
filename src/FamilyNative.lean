import PairNative
import FamilyBudget
import BinaryNative

namespace FamilyNative

variable {q : Nat}

open NativeBranches NativeComb CompilerMarkers PairTags FamilyClassify PairContainers FamilyCode NativeChildren StandardTree

open PairNative (Degree graftDegree leafDegree markerDegree listDegree itemDegree)

theorem degree (J : Nat) (P : Patterns q) (t : Point q) : Degree (ar J) (enc J P t) := by
  let z := recCode J P t
  have child (j : StandardTree.Branch t) : Degree (ar J) (z j) := degree J _ (pointAt t j)
  have large : 3≤ar J := by dsimp [ar]; omega
  rw [unfoldCode]
  apply graftDegree _ (show J+1≤ar J by dsimp [ar]; omega)
  intro i; cases i using Fin.cases with
  | zero =>
    apply listDegree large _ (markerDegree (ar J) (level P-1))
    intro x hx
    rcases List.mem_cons.mp hx with rfl|mem
    · exact itemDegree large _ _ _ (leafDegree _)
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
      exact itemDegree large _ _ _ (child j)
  | succ i =>
    change Degree (ar J) (side J P t z i)
    unfold side; split
    · exact child _
    · exact markerDegree (ar J) (level P)
termination_by mass t
decreasing_by exact smaller t _

noncomputable def nativePatterns (p : Fin q → TreeResearch.Tree q) (k : Fin q) := BinaryNative.top (p k)
noncomputable def code (J : Nat) (p : Fin q → TreeResearch.Tree q) (T : TreeResearch.Tree q) :=
  enc J (nativePatterns p) (BinaryNative.top T)

/-- Finite-colour compiler on arbitrary native meet tables: an explicit monochrome code
with fixed positive branching arity, native reflection and the stated charge. -/
theorem compiler {J : Nat} (big : 64≤J) (palette : q≤J) (p : Fin q → TreeResearch.Tree q)
    (pureP : ∀ k v, (p k).colour v=k) (size : ∀ k, (p k).n≤J) :
    (∀ T, ∃ ks : Fin (J+1) → Mono, code J p T=graft 0 ks) ∧
    (∀ T, Degree (ar J) (code J p T) ∧ (real (code J p T)).n≤(ar J)^(8*J^2)*T.n) ∧
    ∀ S T, (∀ k, ¬Nonempty (TreeResearch.Embedding (p k) S)) →
      (∀ k, ¬Nonempty (TreeResearch.Embedding (p k) T)) →
      Nonempty (TreeResearch.Embedding (real (code J p S)) (real (code J p T))) →
      Nonempty (TreeResearch.Embedding S T) := by
  let P := nativePatterns p
  have fits : Fits J P := by intro k; rw [show mass (P k)=(p k).n from full _]; exact size k
  have pure : Pure P := fun k v _ => pureP k v
  refine ⟨?_,?_,?_⟩
  · intro T; unfold code; rw [unfoldCode]; exact ⟨_,rfl⟩
  · intro T
    have h := FamilyBudget.size P (BinaryNative.top T) fits
    rw [full] at h
    have lim := Nat.mul_le_mul_right T.n (FamilyBudget.unitCap J big palette)
    exact ⟨degree J P (BinaryNative.top T),Nat.le_trans (Nat.le_trans (Nat.le_add_right ..) h) lim⟩
  · intro S T s t emb
    apply BinaryNative.whole.mp
    exact FamilyReflection.reflects (by omega) P pure fits (BinaryNative.top S) (BinaryNative.top T)
      (fun k h => s k (BinaryNative.whole.mp h)) (fun k h => t k (BinaryNative.whole.mp h))
      ((NativeBranches.exact ..).mpr emb)

#print axioms degree
#print axioms compiler
end FamilyNative
