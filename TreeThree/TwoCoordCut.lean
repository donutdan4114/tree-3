import OrdinaryQuadrant

/-! Equality in the strip estimate for the two-coordinate game.
The budget w here pays 1+x+y, as in OrdinaryQuadrant. -/
namespace TreeThree.TwoCoord
open OrdinaryQuadrant

private theorem strictPay (B A : Nat) (h : B+2 ≤ A) (large : 2 ≤ B)
    (d : Nat) (two : 2 ≤ d) : A+1+d*B+d*d < 2^d*A := by
  cases d with
  | zero => omega
  | succ d =>
    have ub := pay B A h d (by omega)
    have extra : B+2*d+1 < 2^d*A := by
      have t := Nat.mul_le_mul_right A (linearPow d)
      have u := Nat.mul_le_mul_left d (by omega : 2 ≤ A)
      rw [Nat.add_mul] at t
      omega
    rw [Nat.pow_succ,Nat.mul_assoc,show 2*A=A+A by omega,Nat.mul_add]
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

private theorem stripEq {k k' w e d t : Nat} (clock : k+2≤w) (drop : k=k'+d)
    (pos : 0<d) (span : t+1≤w-k+d)
    (eq : 2^k*(w+e-k+2) ≤ 2^k'*(w+1+(e+d*t)-k'+2)) :
    d = 1 ∧ e = 0 ∧ t = w-k := by
  let B := w-k
  let A := w+e-k+2
  have a : B+2 ≤ A := by dsimp [B,A]; omega
  have large : 2 ≤ B := by dsimp [B]; omega
  have avail : t+1 ≤ B+d := span
  have u := Nat.mul_le_mul_left d avail
  simp only [Nat.mul_add,Nat.mul_one] at u
  have inside : w+1+(e+d*t)-k'+2 ≤ A+1+d*B+d*d := by
    dsimp only [A] at *
    omega
  change 2^k*A ≤ _ at eq
  rw [drop,Nat.pow_add,Nat.mul_assoc] at eq
  have rev := Nat.le_of_mul_le_mul_left eq (Nat.two_pow_pos k')
  have one : d = 1 := by
    apply Classical.byContradiction; intro ne
    have := strictPay B A a large d (by omega)
    omega
  subst d
  dsimp [A] at rev
  simp only [Nat.pow_one,Nat.one_mul] at rev
  omega

/-- An optimal drop in either coordinate has width one, with no finite
exceptions left. The new point spends the whole budget. -/
theorem cutEq {p r w : Nat} {extra xs : List Cell} {x : Cell}
    (play : Play w (x::xs)) (cover : Covered p r extra (x::xs))
    (clock : p+r+2 ≤ w)
    (eq : w+(x::xs).length+2 = 2^(p+r)*(w+extra.length-(p+r)+2))
    (hit : x.1 < p ∨ x.2 < r) :
    extra.length = 0 ∧
      ((p=x.1+1 ∧ x.2=r+(w-(p+r))) ∨ (r=x.2+1 ∧ x.1=p+(w-(p+r)))) := by
  have upper := coverUpper play.2.2 (coverCut cover play.2.1) (by omega)
  simp only [afterCut,List.length_append,rectLength] at upper
  rw [List.length_cons] at eq
  have fit := play.1
  unfold weight at fit
  rw [show w+1+xs.length=w+(xs.length+1) by omega] at upper
  rw [eq] at upper
  have rev := upper
  by_cases hp : x.1<p <;> by_cases hr : x.2<r
  · rw [Nat.min_eq_right (Nat.le_of_lt hp),Nat.min_eq_right (Nat.le_of_lt hr),
        Nat.sub_eq_zero_of_le (Nat.le_of_lt hr),Nat.sub_eq_zero_of_le (Nat.le_of_lt hp)] at rev
    simp only [Nat.mul_zero,Nat.zero_mul,Nat.add_zero] at rev
    have aux := stripEq (k:=p+r) (k':=x.1+x.2) (e:=extra.length)
      (d:=p+r-(x.1+x.2)) (t:=0) clock (by omega) (by omega) (by omega)
      (by simpa using rev)
    omega
  · rw [Nat.min_eq_right (Nat.le_of_lt hp),Nat.min_eq_left (by omega : r≤x.2),
      Nat.sub_eq_zero_of_le (Nat.le_of_lt hp)] at rev
    simp only [Nat.zero_mul,Nat.add_zero] at rev
    have aux := stripEq clock (by omega) (by omega) (by omega) rev
    omega
  · rw [Nat.min_eq_left (by omega : p≤x.1),Nat.min_eq_right (Nat.le_of_lt hr),
      Nat.sub_eq_zero_of_le (Nat.le_of_lt hr)] at rev
    simp only [Nat.mul_zero,Nat.add_zero] at rev
    rw [Nat.mul_comm (x.1-p)] at rev
    have aux := stripEq clock (by omega) (by omega) (by omega) rev
    omega
  · omega

#print axioms cutEq
end TreeThree.TwoCoord
