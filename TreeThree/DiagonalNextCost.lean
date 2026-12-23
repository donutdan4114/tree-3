import TreeThree.DiagonalNextMath

/-! Explicit allowances. The factor 100 per row absorbs both marker
growth and the cost of running the preceding diagonal. -/
namespace TreeThree.DiagonalNext
open SafeGrowth (gain gainWeak funds last)
open GoucherRuns (weak)
open BoostNext (cost width Strong gainSteps forward)
open MarkerGrowth (iterate)

def factor (r : Nat) := 100^r
def price (r h : Nat) := factor r * cost h

variable {r n h i x : Nat} {g : Nat → Nat}

theorem pos (r : Nat) : 1 ≤ factor r := Nat.one_le_pow _ _ (by decide)

theorem size (i : Nat) : (mark (i+1)).nodes.length = 3*(mark i).nodes.length + 4 := by
  rw [mark,spikeSize,spikeSize]
  omega

theorem even (r : Nat) : (mark (2*r)).nodes.length ≤ 3*factor r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Nat.mul_succ,size,size,factor,Nat.pow_succ]
    unfold factor at ih
    have h := pos r
    unfold factor at h
    omega

theorem odd (r : Nat) : (mark (2*r+1)).nodes.length ≤ 13*factor r := by
  rw [size]
  have := even r
  have := pos r
  omega

theorem advance (r h : Nat) :
    width h*(mark (2*r)).nodes.length + 2 + (8+price r h) ≤ price r (h+1) := by
  have b := Nat.mul_le_mul_left (width h) (even r)
  rw [Nat.mul_comm 3,← Nat.mul_assoc,Nat.mul_comm (width h) (factor r)] at b
  rw [price,price,BoostNext.advance,BoostNext.price,Nat.mul_add,Nat.mul_add,Nat.mul_add,
    Nat.mul_comm 3,← Nat.mul_assoc]
  have := pos r
  omega

theorem budget (r : Nat) :
    (mark (2*r+1)).nodes.length + 2 + (8+2*price r 0) ≤ price (r+1) 0 := by
  have := odd r
  have := pos r
  unfold price factor at *
  rw [Nat.pow_succ,show cost 0 = 3 from rfl]
  omega

theorem minPrice (r h : Nat) : 3 ≤ price r h :=
  (BoostNext.minCost h).trans (Nat.le_mul_of_pos_left _ (pos r))

theorem amplify (s : Fast g) (hx : 20 ≤ x) :
    100*g x ≤ iterate g 18 x := by
  have times (d : Nat) : 3^d*g x ≤ iterate g (d+1) x := by
    induction d with
    | zero => rw [Nat.pow_zero,Nat.one_mul]; exact Nat.le_refl _
    | succ d ih =>
      have := gainSteps s.1 hx (d+1)
      have a := s.1 (iterate g (d+1) x) (by omega)
      rw [show cost 0 = 3 from rfl] at a
      rw [Nat.pow_succ,Nat.mul_right_comm _ 3,last]
      omega
  exact (Nat.mul_le_mul_right (g x) (by decide : 100 ≤ 3^5)).trans
    ((times 5).trans (forward s.1 hx (by decide : 5+1≤18)))

theorem scaled (lo : 20 ≤ n) (hx : 20 ≤ x) (r : Nat) :
    factor r * gain x ≤ family n r x := by
  induction r with
  | zero => rw [factor,Nat.pow_zero,Nat.one_mul]; exact Nat.le_refl _
  | succ r ih =>
    rw [factor,Nat.pow_succ,Nat.mul_comm _ 100,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 100 ih).trans
      ((amplify ((chain lo).1 r) hx).trans ((chain lo).2 _ _ hx))

noncomputable def level (n r : Nat) := rowFn n (family n r)

theorem rowSound (lo : 20 ≤ n) (r : Nat) : Chain (level n r) := rowChain lo ((chain lo).1 r)

theorem strong (lo : 20 ≤ n) (r h : Nat) : Strong (level n r h) (price r h) := by
  induction h with
  | zero =>
    intro x hx
    have a := Nat.mul_le_mul_left (factor r) (funds hx)
    rw [Nat.mul_add,Nat.mul_one] at a
    rw [price,Nat.mul_assoc,show cost 0=3 from rfl]
    apply Nat.le_trans _ (scaled lo hx r)
    have := pos r
    omega
  | succ h ih =>
    intro x hx
    have p : price r (h+1) ≤ 100 * price r h := by
      have b := Nat.mul_le_mul_left (factor r) (BoostNext.bounded h)
      unfold price
      rw [←Nat.mul_assoc] at b
      omega
    have q := Nat.mul_le_mul_right x p
    rw [Nat.mul_assoc] at q
    have a := ih x hx
    have b := (amplify ((rowSound lo r).1 h) hx).trans ((rowSound lo r).2 h _ hx)
    omega

theorem enoughRow (lo : 20 ≤ n) (hx : 20 ≤ x) (r h : Nat) :
    2*price r x + 1 ≤ level n r h x := by
  have a := Nat.mul_le_mul_left (factor r) ((BoostNext.sufficient hx).trans (gainWeak x (by omega)))
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm] at a
  have := pos r
  unfold price
  exact Nat.le_trans (by omega : 2*(factor r * cost x)+1 ≤ factor r*gain x)
    ((scaled lo hx r).trans (taller (rowSound lo r) hx (Nat.zero_le h)))

theorem enoughSuper (lo : 20 ≤ n) (hx : 20 ≤ x) (r : Nat) :
    2*price x 0 + 1 ≤ family n r x := by
  have lg : 7*x+3 ≤ 2^(x-1) := by
    induction x,hx using Nat.le_induction with
    | base => decide
    | succ x h ih =>
      rw [show x+1-1=x-1+1 by omega,Nat.pow_succ]
      omega
  have a := Nat.pow_le_pow_left (by decide : 100 ≤ 2^7) x
  rw [←Nat.pow_mul] at a
  have h := (Spine.weakExp (x-1) (by omega)).trans (gainWeak _ (by omega))
  have b := Nat.pow_le_pow_right (by decide : 0 < 2) (lg.trans h)
  rw [Nat.pow_add] at b
  have w := Spine.weakExp (gain (x-1)) (by omega)
  have eq : weak (gain (x-1)) = gain x := by
    conv => rhs; rw [gain,show x=x-1+1 by omega,last]
    rfl
  rw [eq] at w
  have := pos x
  rw [price,show cost 0=3 from rfl]
  unfold factor at *
  apply Nat.le_trans _ (taller (chain lo) hx (Nat.zero_le r))
  change _ ≤ gain x
  omega

end TreeThree.DiagonalNext
