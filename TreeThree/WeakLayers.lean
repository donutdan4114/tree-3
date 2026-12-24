import TreeThree.WeakLayersStep

/-! Upper endpoints H for the two-layer games used in the binary
continuation of weak tree(3). All four integer evaluations reduce
in the kernel. -/
namespace TreeThree.WeakLayers
open TreeResearch

variable {d l b e i r t a c : Nat} {k : Option Nat} {xs : List Move}


private def read : Move → Sorted.Pair
  | .point (_,b,c) => (b,c)
  | .line _ _ => (0,0)

private theorem rootOnly (h : Rows d (some 0) 0 xs) (x : Move) (m : x ∈ xs) :
    ∃ b c, x = .point (0,b,c) := by
  have ok := h.1.2 _ m
  have cap := h.2 _ m
  cases x with
  | line => contradiction
  | point x =>
    obtain ⟨a,b,c⟩ := x
    have le : a ≤ 1 := ok.2
    have cut : a=1 → b < 0 := cap
    have eq : a=0 := by omega
    exact ⟨b,c,by rw [eq]⟩

private theorem bottom (h : Rows d (some 0) 0 xs) : d+xs.length+1 ≤ Sorted.F d := by
  have play : Sorted.Pairs d (xs.map read) := by
    induction xs generalizing d with
    | nil => exact ⟨trivial,by simp⟩
    | cons x xs ih =>
      obtain ⟨b,c,rfl⟩ := rootOnly h x (.head _)
      obtain ⟨leg,ord⟩ := ih h.tail
      rw [List.map_cons]
      refine ⟨⟨?_,?_,leg⟩,?_⟩
      · have fit : 0+b+c ≤ d := h.1.1.1
        change b+c ≤ d
        omega
      · intro y m cmp
        obtain ⟨u,j,rfl⟩ := List.mem_map.mp m
        obtain ⟨v,z,rfl⟩ := rootOnly h.tail u j
        exact h.1.1.2.1 _ j ⟨Nat.le_refl _,cmp⟩
      intro y m
      rcases List.mem_cons.mp m with rfl|m
      · exact (h.1.2 _ (.head _)).1
      exact ord _ m
  have bound := Sorted.pairUpper play
  rwa [List.length_map] at bound

private theorem recur (h : Rows d k l xs) (depth : fuel d k l ≤ t) :
    d+xs.length+1 ≤ recCap t d k l := by
  induction t generalizing d k l xs with
  | zero =>
    unfold fuel at depth
    omega
  | succ t ih =>
    rw [recCap]
    split
    next base =>
      obtain ⟨rfl,rfl⟩ := base
      exact bottom h
    cases xs with
    | nil => exact Nat.le_max_left _ _
    | cons x xs =>
      apply Nat.le_trans _ (Nat.le_max_right _ _)
      cases x with
      | line i r =>
        have fit : 2+r ≤ d := h.1.1.1
        have il : i < l := h.1.2 _ (.head _)
        cases l with
        | zero => contradiction
        | succ l =>
          apply Nat.le_trans _ (Nat.le_max_left _ _)
          rw [if_pos (by omega : l+1>0 ∧ 2≤d)]
          obtain ⟨ys,leg,len⟩ := lineFirst h
          have cap := ih leg (lineDepth (by omega) depth)
          rw [List.length_cons]
          exact Nat.le_trans (by omega : d+(xs.length+1)+1 ≤ 2*d-1+ys.length+1) cap
      | point x =>
        obtain ⟨a,b,c⟩ := x
        have ord : b ≤ c ∧ a ≤ 1 := h.1.2 _ (.head _)
        have fit : a+b+c ≤ d := h.1.1.1
        apply Nat.le_trans _ (Nat.le_max_right _ _)
        rcases (by omega : a=0 ∨ a=1) with rfl|rfl
        · apply Nat.le_trans _ (Nat.le_max_left _ _)
          rw [List.length_cons,show d+(xs.length+1)+1=d+xs.length+2 by omega]
          exact Nat.le_trans (zeroFirst h) (atMost _ (by omega : b < d/2+1))
        apply Nat.le_trans _ (Nat.le_max_right _ _)
        have small : restricted k b := h.2 _ (.head _) rfl
        obtain ⟨ys,leg,len⟩ := oneFirst h
        have cap := ih leg (pointDepth small (by omega) depth _)
        apply Nat.le_trans _ (atMost _ (under (by omega : b < (d+1)/2) small))
        rw [List.length_cons]
        apply Nat.le_trans _ cap
        omega

theorem upper (h : Rows d k l xs) : d+xs.length+1 ≤ H d k l :=
  recur h (Nat.le_refl _)

theorem top (h : Play d l xs) : d+xs.length+1 ≤ H d none l := by
  apply upper
  refine ⟨h,?_⟩
  intro x _
  cases x with
  | line => trivial
  | point => exact fun _ => trivial

theorem nine (h : Play 9 0 xs) : 9+xs.length+1 ≤ 422212465065980 := by
  have cap := top h
  rwa [H9] at cap

theorem five (h : Play 5 1 xs) : 5+xs.length+1 ≤ 422212465065980 := by
  have cap := top h
  rwa [H5] at cap

theorem eight (h : Play 8 0 xs) : 8+xs.length+1 ≤ 6442450940 := by
  have cap := top h
  rwa [H8] at cap

theorem four (h : Play 4 1 xs) : 4+xs.length+1 ≤ 25165820 := by
  have cap := top h
  rwa [H4] at cap

theorem plain {us : List Sorted.Triple} (h : Sorted.Play d us)
    (low : ∀ x ∈ us, x.1 ≤ 1) : Play d 0 (us.map Move.point) := by
  refine ⟨transfer Move.point (fun e => e) (fun _ => Nat.le_refl _) h.1,?_⟩
  intro x m
  obtain ⟨y,u,rfl⟩ := List.mem_map.mp m
  exact ⟨h.2 y u,low y u⟩

theorem ninePlain {us : List Sorted.Triple} (h : Sorted.Play 9 us)
    (low : ∀ x ∈ us, x.1 ≤ 1) : 9+us.length+1 ≤ 422212465065980 := by
  have cap := nine (plain h low)
  rwa [List.length_map] at cap

theorem eightPlain {us : List Sorted.Triple} (h : Sorted.Play 8 us)
    (low : ∀ x ∈ us, x.1 ≤ 1) : 8+us.length+1 ≤ 6442450940 := by
  have cap := eight (plain h low)
  rwa [List.length_map] at cap

#print axioms upper
#print axioms nine
#print axioms five
#print axioms eight
#print axioms four
#print axioms ninePlain
#print axioms eightPlain
end TreeThree.WeakLayers
