import TreeThree.WeakRootDrop

/-! When a sorted pair comes first, prepay the finite triangle
in the higher rows. Each lower row is a single line. -/
namespace TreeThree.WeakRoot
open TreeResearch

variable {s i j r d b c : Nat} {L : List Nat} {xs : List Move}


private def lower (b : Nat) : Move → Bool
  | .line _ _ => true
  | .point x => decide (x.1 < b)

private def code (b : Nat) : Move → NativeSheets.Tag
  | .line i r => .line (b+i) r
  | .point x => .line x.1 x.2

private theorem lines (h : Play s L xs) (pos : ∀ c ∈ L, 1 ≤ c) (big : 1 ≤ s)
    (small : ∀ x ∈ xs, lower b x = true) : s+xs.length ≤ s*2^(b+L.length) := by
  have play : NativeSheets.Play (s-1) (xs.map (code b)) := by
    induction xs generalizing s with
    | nil => trivial
    | cons x xs ih =>
      have tail := ih h.tail (by omega) (fun _ m => small _ (.tail _ m))
      rw [show s+1-1=s-1+1 by omega] at tail
      refine ⟨?_,?_,tail⟩
      · have fit := h.1.1
        have ok := h.2 x (.head _)
        cases x with
        | point y =>
          simp only [cost,Sorted.weight,code,NativeSheets.weight] at fit ⊢
          omega
        | line i r =>
          have := entry (i:=i) pos ok
          simp only [cost,code,NativeSheets.weight] at fit ⊢
          omega
      · intro y m bad
        obtain ⟨z,n,rfl⟩ := List.mem_map.mp m
        apply h.1.2.1 _ n
        have lo := small x (.head _)
        have hi := small z (.tail _ n)
        cases x <;> cases z <;>
          simp only [lower,decide_eq_true_eq,code,NativeSheets.below,below,Sorted.lePair]
            at lo hi bad ⊢ <;> omega
  have bound := NativeSheets.lineBound (b+L.length) (s-1) _ play (by
    intro y m
    obtain ⟨z,n,rfl⟩ := List.mem_map.mp m
    have ok := h.2 z n
    have lo := small z n
    cases z <;> simp only [lower,decide_eq_true_eq,allowed,code,NativeSheets.Within]
      at lo ok ⊢ <;> omega)
  rw [List.length_map,show s-1+1=s by omega] at bound
  omega

private theorem triangle (b e : Nat) : WeakLayers.strip none b e = Sorted.delta e := by
  induction e generalizing b with
  | zero => rfl
  | succ e ih =>
    rw [WeakLayers.strip,if_pos (by simp [WeakLayers.lim]),ih]
    unfold Sorted.delta
    have eq : (e+1)*(e+1+1) = e*(e+1)+2*e+2 := by
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
      omega
    omega

private def project : WeakLayers.Move → Move
  | .line i r => .line i r
  | .point x => .point x.2

def pairCap (s l b : Nat) := (s+1+Sorted.delta (s-1-2*b))*2^(b+l)

theorem pairFirst (h : Play s L (.point (b,c) :: xs)) (pos : ∀ c ∈ L, 1 ≤ c) :
    s+(xs.length+1) ≤ pairCap s L.length b := by
  let bad := (WeakLayers.points 0 none b (s-1-2*b)).map project
  have length : bad.length ≤ Sorted.delta (s-1-2*b) := by
    unfold bad
    rw [List.length_map,WeakLayers.count,triangle]
    exact Nat.le_refl _
  have deleted (x) (m : x ∈ xs) (no : lower b x = false) : x ∈ bad := by
    cases x with
    | line => contradiction
    | point y =>
      have lo : b ≤ y.1 := by simpa [lower] using no
      have hi : y.2 < c := Nat.lt_of_not_ge (fun ge => h.1.2.1 _ m ⟨lo,ge⟩)
      have ord : y.1 ≤ y.2 := h.tail.2 _ m
      have fit : 1+(b+c) ≤ s := h.1.1
      have lt : y.2 < b+(s-1-2*b) := by omega
      exact List.mem_map.mpr ⟨_,WeakLayers.inPoints 0
        (by trivial : WeakLayers.restricted none y.1) lo ord lt,rfl⟩
  obtain ⟨ys,leg,len,inside⟩ := discard h.tail (lower b) bad deleted length
  exact Nat.le_trans (by omega) (lines leg pos (by omega) inside)

#print axioms pairFirst
end TreeThree.WeakRoot
