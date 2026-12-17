import PairBudget
import BinaryNative

namespace PairNative
open NativeBranches NativeComb CompilerMarkers PairTags PairClassify PairContainers PairCode NativeChildren StandardTree

def Degree (d : Nat) (s : Mono) := ¬Enters (marker (d+1) 1) s

theorem graftDegree (kids : Fin n → Mono) (small : n≤d) (valid : ∀ i, Degree d (kids i)) :
    Degree d (graft 0 kids) := by
  intro e; obtain ⟨i,hit⟩ := forcedDive _ _ _ _ (show n<d+1 by omega) e; exact valid i hit
theorem leafDegree (d : Nat) : Degree d leaf := graftDegree _ (Nat.zero_le _) (fun i => i.elim0)
theorem markerDegree (d h : Nat) : Degree d (marker d h) := by
  induction h with
  | zero => exact leafDegree _
  | succ h ih => exact graftDegree _ (Nat.le_refl d) (fun _ => ih)
theorem stemDegree {d : Nat} (pos : 1≤d) (h : Nat) {s : Mono} (ok : Degree d s) :
    Degree d (MarkerRank.stem h s) := by
  induction h with
  | zero => exact ok
  | succ h ih => exact graftDegree _ pos (fun _ => ih)
theorem triDegree {d : Nat} (large : 3≤d) {a b c : Mono} (aa : Degree d a) (bb : Degree d b)
    (cc : Degree d c) : Degree d (tri a b c) := by
  apply graftDegree _ large
  intro i; rcases cases3 i with rfl|rfl|rfl <;> assumption
theorem itemDegree {d : Nat} (large : 3≤d) (h K i : Nat) {p : Mono} (dp : Degree d p) :
    Degree d (item d h K i p) :=
  triDegree large dp (stemDegree (by omega) _ (markerDegree d h)) (stemDegree (by omega) _ (markerDegree d h))

theorem listDegree {d : Nat} (large : 3≤d) (bar : Mono) (b : Degree d bar) (xs : List Mono)
    (ok : ∀ x∈xs, Degree d x) : Degree d (items bar xs) := by
  induction xs with
  | nil => exact b
  | cons x xs ih => exact triDegree large (ok x (by simp)) (ih (fun v hv => ok v (List.mem_cons_of_mem _ hv))) b

theorem degree (J : Nat) (P : Patterns) (t : Point 2) : Degree (ar J) (enc J P t) := by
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

noncomputable def nativePatterns (p : Fin 2 → TreeResearch.Tree 2) (k : Fin 2) := BinaryNative.top (p k)
noncomputable def code (J : Nat) (p : Fin 2 → TreeResearch.Tree 2) (T : TreeResearch.Tree 2) :=
  enc J (nativePatterns p) (BinaryNative.top T)

/-- Lemma 2 on arbitrary native meet tables: an explicit monochrome code
with fixed positive branching arity, native reflection and the stated charge. -/
theorem lemma2 {J : Nat} (big : 64≤J) (p : Fin 2 → TreeResearch.Tree 2)
    (pureP : ∀ k v, (p k).colour v=k) (size : ∀ k, (p k).n≤J) :
    (∀ T, ∃ ks : Fin (J+1) → Mono, code J p T=graft 0 ks) ∧
    (∀ T, Degree (ar J) (code J p T) ∧ (real (code J p T)).n≤(ar J)^(8*J)*T.n) ∧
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
    have h := PairBudget.size P (BinaryNative.top T) fits
    rw [full] at h
    have lim := Nat.mul_le_mul_right T.n (PairBudget.unitCap J big)
    exact ⟨degree J P (BinaryNative.top T),Nat.le_trans (Nat.le_trans (Nat.le_add_right ..) h) lim⟩
  · intro S T s t emb
    apply BinaryNative.whole.mp
    exact PairReflection.reflects (by omega) P pure fits (BinaryNative.top S) (BinaryNative.top T)
      (fun k h => s k (BinaryNative.whole.mp h)) (fun k h => t k (BinaryNative.whole.mp h))
      ((NativeBranches.exact ..).mpr emb)

#print axioms degree
#print axioms lemma2
end PairNative
