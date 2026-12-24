import TreeThree.WeakLayersCut

/-! The integer recurrence H. The explicit fuel allows reduction
by the kernel. The recursion has enough depth whenever the number
of remaining lines plus the row bound fits in the fuel. -/
namespace TreeThree.WeakLayers
open TreeResearch

variable {d l b e i r t a c : Nat} {k : Option Nat} {xs : List Move}


def biggest (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => max (biggest f n) (f n)

theorem atMost (f : Nat → Nat) {n : Nat} (lt : b < n) : f b ≤ biggest f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [biggest]
    by_cases same : b = n
    · rw [same]; exact Nat.le_max_right _ _
    exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

def charge (k : Option Nat) (d b : Nat) :=
  strip none b (d-2*b) + strip k b (d-2*b)

def zeroCap (d : Nat) (k : Option Nat) (l b : Nat) :=
  (d+2+charge k d b)*2^(b+lim k b+l)

def fuel (d : Nat) (k : Option Nat) (l : Nat) :=
  (match k with
  | none => (d+1)*2^l
  | some r => r) + l + 1

def recCap : Nat → Nat → Option Nat → Nat → Nat
  | 0,_,_,_ => 0
  | n+1,d,k,l =>
    if k = some 0 ∧ l = 0 then Sorted.F d else
    max (d+1) (max (if l>0 ∧ 2≤d then recCap n (2*d-1) k (l-1) else 0)
      (max (biggest (zeroCap d k l) (d/2+1))
        (biggest (fun b => recCap n (d+1+strip k b (d-1-2*b)) (some b) l)
          (lim k ((d+1)/2)))))

def H (d : Nat) (k : Option Nat) (l : Nat) := recCap (fuel d k l) d k l

theorem lineDepth (s : 2 ≤ d) (f : fuel d k (l+1) ≤ t+1) :
    fuel (2*d-1) k l ≤ t := by
  cases k with
  | some r => simp only [fuel] at *; omega
  | none =>
    simp only [fuel] at *
    rw [show 2*d-1+1=2*d by omega,Nat.mul_comm 2 d,Nat.mul_assoc,
      Nat.mul_comm 2 (2^l),←Nat.pow_succ]
    change d*2^(l+1)+l+1 ≤ t
    have : d*2^(l+1) ≤ (d+1)*2^(l+1) := Nat.mul_le_mul_right _ (Nat.le_succ d)
    omega

theorem pointDepth (lt : restricted k b) (s : b ≤ d) (f : fuel d k l ≤ t+1) (e : Nat) :
    fuel e (some b) l ≤ t := by
  cases k with
  | some r => simp only [fuel,restricted] at *; omega
  | none =>
    simp only [fuel] at *
    have := Nat.le_mul_of_pos_right (d+1) (Nat.two_pow_pos l)
    omega

set_option maxHeartbeats 3000000 in
theorem H9 : H 9 none 0 = 422212465065980 := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem H5 : H 5 none 1 = 422212465065980 := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem H8 : H 8 none 0 = 6442450940 := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem H4 : H 4 none 1 = 25165820 := by decide +kernel

#print axioms H9
#print axioms H5
#print axioms H8
#print axioms H4
end TreeThree.WeakLayers
