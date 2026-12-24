import TreeThree.WeakRootBase
import TreeThree.WeakLayersCut

/-! Remove a finite collection of moves, paying for them before
the retained list. If a line was used first, remove its entire
history and renumber the remaining lines consecutively. -/
namespace TreeThree.WeakRoot
open TreeResearch

variable {s i j r d b c : Nat} {L : List Nat} {xs : List Move}


theorem Play.tail {x : Move} (h : Play s L (x::xs)) : Play (s+1) L xs :=
  ⟨h.1.2.2,fun _ m => h.2 _ (.tail _ m)⟩

theorem entry (pos : ∀ c ∈ L, 1 ≤ c) (lt : i < L.length) : 1 ≤ L[i]?.getD 0 := by
  rw [List.getElem?_eq_getElem lt]
  exact pos _ (List.getElem_mem _)

private theorem distinct (h : Legal below (cost L) s xs) : xs.Nodup := by
  induction xs generalizing s with
  | nil => exact .nil
  | cons x xs ih =>
    refine List.nodup_cons.mpr ⟨fun m => h.2.1 x m ?_,ih h.2.2⟩
    cases x <;> simp [below,Sorted.lePair]

private theorem filtered (keep : Move → Bool) (xs : List Move) :
    (xs.filter keep).length + (xs.filter fun x => !(keep x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : keep x <;> simp [List.filter_cons,h] <;> omega

theorem discard (h : Play s L xs) (keep : Move → Bool) (bad : List Move)
    (deleted : ∀ x ∈ xs, keep x = false → x ∈ bad) (limit : bad.length ≤ d) :
    ∃ ys, Play (s+d) L ys ∧ xs.length ≤ ys.length+d ∧ ∀ x ∈ ys, keep x = true := by
  have num : (xs.filter fun x => !(keep x)).length ≤ d := by
    refine Nat.le_trans (NativeChildren.count (List.Pairwise.filter _ (distinct h.1)) ?_) limit
    intro x m
    obtain ⟨mem,no⟩ := List.mem_filter.mp m
    exact deleted x mem (by simpa using no)
  have len := filtered keep xs
  exact ⟨_,⟨relax (DecimalExchange.insidePlay _ _ keep h.1) (Nat.add_le_add_left num _),
    fun x m => h.2 _ (List.mem_filter.mp m).1⟩,by omega,fun _ m => (List.mem_filter.mp m).2⟩

private def skip (i j : Nat) := if j<i then j else j-1

private def shrink (i : Nat) : Move → Move
  | .line j v => .line (skip i j) v
  | .point x => .point x

private def other (i : Nat) : Move → Bool
  | .line j _ => decide (j ≠ i)
  | .point _ => true

private theorem renumber (ne : j ≠ i) : (L.eraseIdx i)[skip i j]? = L[j]? := by
  unfold skip
  split
  next h => exact List.getElem?_eraseIdx_of_lt h
  rw [List.getElem?_eraseIdx_of_ge (by omega),show j-1+1=j by omega]

private theorem afterLine (h : Play s L xs) (free : ∀ x ∈ xs, other i x = true)
    (il : i < L.length) : Play s (L.eraseIdx i) (xs.map (shrink i)) := by
  induction xs generalizing s with
  | nil => exact ⟨trivial,by simp⟩
  | cons x xs ih =>
    have tail := ih h.tail (fun _ m => free _ (.tail _ m))
    have move := h.2 x (.head _)
    have first := free x (.head _)
    have lim : allowed (L.eraseIdx i) (shrink i x) := by
      cases x with
      | point => exact move
      | line j v =>
        simp only [other,decide_eq_true_eq,allowed,shrink,skip,
          List.length_eraseIdx_of_lt il] at move first ⊢
        split <;> omega
    rw [List.map_cons]
    refine ⟨⟨?_,?_,tail.1⟩,?_⟩
    · have eq : cost (L.eraseIdx i) (shrink i x) = cost L x := by
        cases x with
        | point => rfl
        | line j v =>
          have ne : j ≠ i := of_decide_eq_true first
          rw [shrink,cost,renumber ne,cost]
      rw [eq]
      exact h.1.1
    · intro y m bad
      obtain ⟨z,n,rfl⟩ := List.mem_map.mp m
      apply h.1.2.1 z n
      have last := free z (.tail _ n)
      cases x <;> cases z <;> simp only [shrink,skip,below,other,decide_eq_true_eq] at bad first last ⊢
      · exact bad
      split at bad <;> split at bad <;> omega
    intro y m
    rcases List.mem_cons.mp m with rfl|m
    · exact lim
    exact tail.2 _ m

def next (s c : Nat) := 2*s-c+1

theorem lineFirst (h : Play s L (.line i r :: xs)) :
    ∃ ys, Play (next s (L[i]?.getD 0)) (L.eraseIdx i) ys ∧
      s+(xs.length+1) ≤ next s (L[i]?.getD 0)+ys.length := by
  have fit : L[i]?.getD 0+r ≤ s := h.1.1
  let bad := (List.range r).map (Move.line i)
  have bounded : bad.length ≤ s-L[i]?.getD 0 := by
    rw [show bad.length=r from by simp [bad]]; omega
  have delete (x) (m : x ∈ xs) (no : other i x = false) : x ∈ bad := by
    cases x with
    | point => contradiction
    | line j v =>
      have eq : j = i := by simpa [other] using no
      subst j
      have lt : v < r := Nat.lt_of_not_ge (fun e => h.1.2.1 _ m ⟨rfl,e⟩)
      exact List.mem_map.mpr ⟨v,List.mem_range.mpr lt,rfl⟩
  obtain ⟨ys,leg,len,inside⟩ := discard h.tail (other i) bad delete bounded
  rw [show s+1+(s-L[i]?.getD 0)=next s (L[i]?.getD 0) by unfold next; omega] at leg
  exact ⟨_,afterLine leg inside (h.2 _ (.head _)),by rw [List.length_map]; unfold next; omega⟩

#print axioms lineFirst
end TreeThree.WeakRoot
