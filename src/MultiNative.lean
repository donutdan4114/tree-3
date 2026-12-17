import MultiBudget
import PairNative

/-! q-colour version of `PairNative.lemma2` (Claude, independent track): an explicit
one-colour code for q-colour trees avoiding one monochromatic pattern of every colour,
with branching degree at most `J+3`, native order reflection and charge `(J+3)^(3qJ+8)`.
The degree lemmas are reused from `PairNative`. -/
namespace MultiNative
open NativeBranches NativeComb CompilerMarkers PairTags MultiClassify PairContainers MultiCode NativeChildren StandardTree
open PairNative (Degree graftDegree leafDegree markerDegree stemDegree triDegree itemDegree listDegree)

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

noncomputable def nativePatterns q (p : Fin q → TreeResearch.Tree q) (k : Fin q) := BinaryNative.top (p k)
noncomputable def code (J : Nat) (p : Fin q → TreeResearch.Tree q) (T : TreeResearch.Tree q) :=
  enc J (nativePatterns q p) (BinaryNative.top T)

/-- Lemma 2 on arbitrary native meet tables: an explicit monochrome code
with fixed positive branching arity, native reflection and the stated charge. -/
theorem lemma2 {J : Nat} (big : 64≤J) (p : Fin q → TreeResearch.Tree q)
    (pureP : ∀ k v, (p k).colour v=k) (size : ∀ k, (p k).n≤J) :
    (∀ T, ∃ ks : Fin (J+1) → Mono, code J p T=graft 0 ks) ∧
    (∀ T, Degree (ar J) (code J p T) ∧ (real (code J p T)).n≤(ar J)^(3*(q*J)+8)*T.n) ∧
    ∀ S T, (∀ k, ¬Nonempty (TreeResearch.Embedding (p k) S)) →
      (∀ k, ¬Nonempty (TreeResearch.Embedding (p k) T)) →
      Nonempty (TreeResearch.Embedding (real (code J p S)) (real (code J p T))) →
      Nonempty (TreeResearch.Embedding S T) := by
  let P := nativePatterns q p
  have fits : Fits J P := by intro k; rw [show mass (P k)=(p k).n from full _]; exact size k
  have pure : Pure P := fun k v _ => pureP k v
  refine ⟨?_,?_,?_⟩
  · intro T; unfold code; rw [unfoldCode]; exact ⟨_,rfl⟩
  · intro T
    have h := MultiBudget.size P (BinaryNative.top T) fits
    rw [full] at h
    have lim := Nat.mul_le_mul_right T.n (MultiBudget.unitCap q J big)
    exact ⟨degree J P (BinaryNative.top T),Nat.le_trans (Nat.le_trans (Nat.le_add_right ..) h) lim⟩
  · intro S T s t emb
    apply BinaryNative.whole.mp
    exact MultiReflection.reflects (by omega) P pure fits (BinaryNative.top S) (BinaryNative.top T)
      (fun k h => s k (BinaryNative.whole.mp h)) (fun k h => t k (BinaryNative.whole.mp h))
      ((NativeBranches.exact ..).mpr emb)

#print axioms degree
#print axioms lemma2
end MultiNative
