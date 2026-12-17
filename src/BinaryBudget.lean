import BinaryClassification
import BinaryTags
namespace BinaryBudget
open StandardTree NativeChildren NativeBranches NativeComb CompilerMarkers BinarySpine BinaryClassification

noncomputable def level (p : TreePoint) := 6*mass p-5
def bar (H : Nat) := 2*2^(6*H+1)
def edge (H : Nat) := 8+2*bar H
def unit (H : Nat) := 1+2*bar H+edge H

theorem childLevel (p : TreePoint) (i : Branch p) : level (pointAt p i)+4≤level p := by
  have := smaller p i; have := NativeChildren.positive (pointAt p i); unfold level; omega

theorem boundedMarker {H k : Nat} {p : TreePoint} (limit : mass p≤H) (le : k≤level p+4) :
    (marker 2 k).nodes.length≤bar H := by
  have pos := NativeChildren.positive p
  have kh : k≤6*H+1 := by unfold level at le; omega
  have v := MarkerRank.sizeUpper (by decide : 2≤2) k
  have pow := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0<2) kh)
  unfold bar; omega

theorem unitBound (H : Nat) (large : 64≤H) : unit H≤(H+2)^(8*H) := by
  have height : 6*H+5≤8*H := by omega
  calc unit H ≤ 2^(6*H+1+4) := by
         unfold unit edge bar; rw [Nat.pow_add 2 (6*H+1) 4,show 2^4=16 from rfl]
         have big : 2≤2^(6*H+1) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤6*H+1)
         omega
    _ ≤ 2^(8*H) := Nat.pow_le_pow_right (by decide) height
    _ ≤ (H+2)^(8*H) := Nat.pow_le_pow_left (by omega) _

private theorem countFilter (l : List α) (j : α) (w : α → Nat) [DecidableEq α]
    (nd : l.Nodup) (h : j∈l) :
    ((l.filter (fun i => decide (i≠j))).map w).sum+w j=(l.map w).sum := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨nx,uniq⟩ := List.nodup_cons.mp nd
    by_cases eq : x=j
    · subst x
      have keep : xs.filter (fun i => decide (i≠j))=xs := List.filter_eq_self.mpr
        (fun i hi => decide_eq_true (fun e => nx (e ▸ hi)))
      simp only [List.filter_cons,ne_self_iff_false,decide_false,Bool.false_eq_true,if_false,keep,List.map_cons,List.sum_cons,Nat.add_comm]
    · have mem := (List.mem_cons.mp h).resolve_left (Ne.symm eq)
      have bound := ih uniq mem
      simp only [List.filter_cons,decide_eq_true eq,if_true,List.map_cons,List.sum_cons]; omega

theorem sideSplit {p t : TreePoint} (n := next p t) (eq : n=next p t := by rfl) :
    mass t = 1+((sides p t).map (fun i => mass (pointAt t i))).sum+
      n.elim 0 (fun i => mass (pointAt t i)) := by
  classical
  rw [eq]
  cases ht : next p t with
  | none =>
    have e : sides p t=branches t := by
      unfold sides; apply List.filter_eq_self.mpr; intro i hi; simp [ht]
    simpa only [e,Option.elim_none,Nat.add_zero] using split t
  | some j =>
    have h := countFilter (branches t) j (fun i => mass (pointAt t i)) (branchesNodup t) (inBranches t j)
    have eqf : sides p t=(branches t).filter (fun i => decide (i≠j)) := by
      unfold sides; apply List.filter_congr; intro i _
      simp [ht,ne_comm]
    rw [eqf]
    simp only [Option.elim_some]
    dsimp at h; dsimp
    have sp := split t; omega

theorem listCharge {xs : List α} (barrier : Mono) (f : α → Mono) (w : α → Nat) (Q : Nat)
    (paid : ∀ a∈xs, 1+(f a).nodes.length≤Q*w a) :
    (listCode barrier (xs.map f)).nodes.length≤barrier.nodes.length+Q*(xs.map w).sum := by
  induction xs with
  | nil => simp [listCode]
  | cons a as ih =>
    have first := paid a (by simp)
    have rem := ih (fun b hb => paid b (List.mem_cons_of_mem _ hb))
    rw [List.map_cons,listCode,sizePair,List.map_cons,List.sum_cons,Nat.mul_add]
    omega

/-- A worse competing branch can be excluded by absence of the three-leaf
star. These binary constructors all preserve this native obstruction. -/
def BinaryCode (s : Mono) := ¬Enters (marker 3 1) s

theorem binaryGraft {n : Nat} (sm : n≤2) (kids : Fin n → Mono)
    (good : ∀ i, BinaryCode (kids i)) : BinaryCode (graft 0 kids) := by
  intro e; obtain ⟨i,h⟩ := forcedDive _ _ _ _ (by omega : n<3) e
  exact good i h

theorem binaryLeaf : BinaryCode leaf := binaryGraft (by decide : 0≤2) _ (fun i => i.elim0)

theorem binaryMarker (h : Nat) : BinaryCode (marker 2 h) := by
  induction h with
  | zero => exact binaryLeaf
  | succ h ih => exact binaryGraft (by decide : 2≤2) _ (fun _ => ih)

theorem binaryStem (n : Nat) {s : Mono} (b : BinaryCode s) : BinaryCode (MarkerRank.stem n s) := by
  induction n with
  | zero => exact b
  | succ n ih => exact binaryGraft (by decide : 1≤2) _ (fun _ => ih)

theorem binaryPair {s t : Mono} (a : BinaryCode s) (b : BinaryCode t) : BinaryCode (pair s t) := by
  apply binaryGraft (by decide : 2≤2)
  intro i; unfold pairKids; split <;> assumption

theorem binaryItem (h K i : Nat) {s : Mono} (b : BinaryCode s) : BinaryCode (BinaryTags.item h K i s) :=
  binaryPair (binaryPair (binaryStem _ (binaryMarker _)) (binaryStem _ (binaryMarker _))) b

theorem binaryList {bar : Mono} (b : BinaryCode bar) (xs : List Mono) (good : ∀ x∈xs, BinaryCode x) :
    BinaryCode (listCode bar xs) := by
  induction xs with
  | nil => exact b
  | cons x xs ih => exact binaryPair (good x (by simp)) (ih (fun y hy => good y (List.mem_cons_of_mem _ hy)))

#print axioms unitBound
#print axioms sideSplit
end BinaryBudget
