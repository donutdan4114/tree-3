import TreeThree.WeakRootPoint
import TreeThree.WeakLayersRec

/-! The root-fork and path game R, with additional independent
lines of given minimum costs. The first move either eliminates one
line or leaves only finitely many high-row points plus lines. -/
namespace TreeThree.WeakRoot
open TreeResearch

variable {s i j r d b c : Nat} {L : List Nat} {xs : List Move}


private def pair : Move → Sorted.Pair
  | .point x => x
  | .line _ _ => (0,0)

theorem noLines (h : Play s [] xs) (big : 1 ≤ s) : s+xs.length ≤ Sorted.F (s-1) := by
  have ok : Sorted.Pairs (s-1) (xs.map pair) := by
    induction xs generalizing s with
    | nil => exact ⟨trivial,by simp⟩
    | cons x xs ih =>
      have tail := ih h.tail (by omega)
      rw [show s+1-1=s-1+1 by omega] at tail
      have first := h.2 x (.head _)
      cases x with
      | line i r => exact False.elim (Nat.not_lt_zero i first)
      | point x =>
        rw [List.map_cons]
        refine ⟨⟨?_,?_,tail.1⟩,?_⟩
        · have fit : 1+Sorted.weight x ≤ s := h.1.1
          rw [pair]; omega
        · intro y m bad
          obtain ⟨z,n,rfl⟩ := List.mem_map.mp m
          cases z with
          | line i r => exact Nat.not_lt_zero i (h.tail.2 _ n)
          | point z => exact h.1.2.1 _ n bad
        · intro y m
          rcases List.mem_cons.mp m with rfl|m
          · exact first
          exact tail.2 _ m
  have bound := Sorted.pairUpper ok
  rw [List.length_map] at bound
  omega

def runB : Nat → Nat → List Nat → Nat
  | 0,s,_ => Sorted.F (s-1)
  | n+1,s,L =>
    max s (max (WeakLayers.biggest (pairCap s L.length) ((s+1)/2))
      (WeakLayers.biggest (fun i =>
        if L[i]?.getD 0 ≤ s then runB n (next s (L[i]?.getD 0)) (L.eraseIdx i)
        else 0) L.length))

def B (s : Nat) (L : List Nat) := runB L.length s L

private theorem bound {n : Nat} (h : Play s L xs) (pos : ∀ c ∈ L, 1 ≤ c) (big : 1 ≤ s)
    (depth : L.length = n) : s+xs.length ≤ runB n s L := by
  induction n generalizing s L xs with
  | zero =>
    have nil := List.length_eq_zero_iff.mp depth
    subst L
    exact noLines h big
  | succ n ih =>
    rw [runB]
    cases xs with
    | nil => exact Nat.le_max_left _ _
    | cons x xs =>
      apply Nat.le_trans _ (Nat.le_max_right _ _)
      cases x with
      | point x =>
        obtain ⟨b,c⟩ := x
        have fit : 1+(b+c) ≤ s := h.1.1
        have ord : b ≤ c := h.2 _ (.head _)
        exact Nat.le_trans (pairFirst h pos) (Nat.le_trans
          (WeakLayers.atMost _ (by omega : b < (s+1)/2)) (Nat.le_max_left _ _))
      | line i r =>
        have il : i < L.length := h.2 _ (.head _)
        have fit : L[i]?.getD 0+r ≤ s := h.1.1
        obtain ⟨ys,leg,len⟩ := lineFirst h
        apply Nat.le_trans _ (Nat.le_max_right _ _)
        apply Nat.le_trans _ (WeakLayers.atMost _ il)
        rw [if_pos (by omega : L[i]?.getD 0 ≤ s)]
        exact Nat.le_trans len (ih leg (fun _ m => pos _ (List.mem_of_mem_eraseIdx m))
          (by unfold next; omega) (by rw [List.length_eraseIdx_of_lt il]; omega))

theorem upper (h : Play s L xs) (pos : ∀ c ∈ L, 1 ≤ c) (big : 1 ≤ s) :
    s+xs.length ≤ B s L := bound h pos big rfl

set_option maxHeartbeats 3000000

theorem twelve (h : Play 12 [5,5] xs) : 12+xs.length ≤ 1048572 := by
  exact Nat.le_trans (upper h (by simp) (by decide)) (by decide +kernel)

theorem eight (h : Play 8 [4,4] xs) : 8+xs.length ≤ 12284 := by
  exact Nat.le_trans (upper h (by simp) (by decide)) (by decide +kernel)

theorem fourteen (h : Play 14 [4,4,4] xs) : 14+xs.length ≤ 211106232532988 := by
  exact Nat.le_trans (upper h (by simp) (by decide)) (by decide +kernel)

theorem nine (h : Play 9 [4,5,6,7] xs) : 9+xs.length ≤ 70368744177660 := by
  exact Nat.le_trans (upper h (by simp) (by decide)) (by decide +kernel)

theorem thirteen (h : Play 13 [5,5] xs) : 13+xs.length ≤ 4194300 := by
  exact Nat.le_trans (upper h (by simp) (by decide)) (by decide +kernel)

theorem eleven (h : Play 11 [5,5,5] xs) : 11+xs.length ≤ 4294967292 := by
  exact Nat.le_trans (upper h (by simp) (by decide)) (by decide +kernel)

theorem twentyThree (h : Play 23 [5,5] xs) : 23+xs.length ≤ 4398046511100 := by
  exact Nat.le_trans (upper h (by simp) (by decide)) (by decide +kernel)

theorem seven (h : Play 7 [4,4,4] xs) : 7+xs.length ≤ 786428 := by
  exact Nat.le_trans (upper h (by simp) (by decide)) (by decide +kernel)

theorem eightThree (h : Play 8 [4,4,4] xs) : 8+xs.length ≤ 12582908 := by
  exact Nat.le_trans (upper h (by simp) (by decide)) (by decide +kernel)

theorem ten (h : Play 10 [4,4] xs) : 10+xs.length ≤ 196604 := by
  exact Nat.le_trans (upper h (by simp) (by decide)) (by decide +kernel)

theorem twenty (h : Play 20 [] xs) : 20+xs.length ≤ 4092 := by
  exact Nat.le_trans (upper h (by simp) (by decide)) (by decide +kernel)

#print axioms upper
#print axioms twelve
#print axioms eight
#print axioms fourteen
#print axioms nine
#print axioms thirteen
#print axioms eleven
#print axioms twentyThree
#print axioms seven
#print axioms eightThree
#print axioms ten
#print axioms twenty
end TreeThree.WeakRoot
