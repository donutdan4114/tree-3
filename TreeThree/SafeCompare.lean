import TreeThree.SafeJump

/-! One jump dominates at least eighteen applications of gain. -/
namespace TreeThree.SafeGrowth
open MarkerGrowth (iterate)
open GoucherRuns

theorem plus (g : Nat → Nat) (a b x : Nat) :
    iterate g (a+b) x = iterate g b (iterate g a x) := by
  induction a generalizing x with
  | zero => rw [Nat.zero_add,iterate]
  | succ a ih => rw [Nat.succ_add,iterate,ih]; rfl

theorem gainMono {a b} (h : a ≤ b) : gain a ≤ gain b := iterSteps weakGrow h

theorem iterMono {g : Nat → Nat} (h : ∀ {a b}, a ≤ b → g a ≤ g b)
    (k : Nat) {x y : Nat} (e : x ≤ y) : iterate g k x ≤ iterate g k y := by
  induction k generalizing x y with
  | zero => exact e
  | succ k ih => rw [iterate,iterate]; exact ih (h e)

theorem gainWeak (m : Nat) (lo : 1 ≤ m) : weak m ≤ gain m := by
  have a := iterGrow weak weakGrow (m-1) 1
  unfold gain
  conv => rhs; rw [show m=m-1+1 by omega,last]
  exact FundingTail.peakMono _ (by omega)

theorem jumpMany {n m : Nat} (lo : 20 ≤ n) (start : 2 ≤ m) :
    iterate gain 18 m ≤ jump n m := by
  let y := iterate (pay n) (m-2) 0
  have head : m-2 ≤ y := by simpa [y] using iterGrow _ (upPay lo) (m-2) 0
  have size := pays lo y
  have big : m ≤ iterate gain m n := by have := iterGrow gain rise m n; omega
  have u := iterMono gainMono 18 big
  rw [←plus] at u
  have v := iterSteps (x:=n) rise (show m+18 ≤ pay n y by omega)
  have eq : jump n m = pay n (pay n y) := by
    unfold jump
    rw [show m=m-2+1+1 by omega,last,last]
  rw [eq]
  exact u.trans v

theorem jumpGrowth {n m : Nat} (lo : 20 ≤ n) (sm : 2 ≤ m) (d : Nat) :
    iterate gain (18*d) m ≤ iterate (jump n) d m := by
  induction d with
  | zero => rw [Nat.mul_zero,iterate,iterate]
  | succ d ih =>
    have a := iterGrow gain rise (18*d) m
    rw [Nat.mul_succ,plus,last (jump n)]
    exact (iterMono gainMono 18 ih).trans (jumpMany lo (by omega))

theorem jumpReach {n m : Nat} (lo : 20 ≤ n) (sm : 2 ≤ m) {d k : Nat} (h : k ≤ 18*d) :
    iterate gain k m ≤ iterate (jump n) d m :=
  (iterSteps rise h).trans (jumpGrowth lo sm d)

theorem jumpLt {n m : Nat} (lo : 20 ≤ n) (sm : 2 ≤ m) {d k : Nat} (h : k < 18*d) :
    iterate gain k m < iterate (jump n) d m := by
  have next : iterate gain k m < iterate gain (k+1) m := by rw [last]; exact rise _
  exact next.trans_le (jumpReach lo sm h)

theorem moreJumps {n m : Nat} (lo : 20 ≤ n) (sm : 2 ≤ m) {d k : Nat} (h : k ≤ d) :
    iterate (jump n) k m ≤ iterate (jump n) d m := by
  induction d,h using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ d _ ih =>
    have := jumpGrowth lo sm d
    have := iterGrow gain rise (18*d) m
    rw [last]
    exact ih.trans (jumpReach lo (by omega) (d:=1) (k:=0) (by decide))

#print axioms jumpMany
#print axioms jumpGrowth
#print axioms jumpLt
end TreeThree.SafeGrowth
