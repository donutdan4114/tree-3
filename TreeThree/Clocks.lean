import TreeThree.Layers

/-!
Shifted Ackermann functions for counting the intervals of a controlled
sequence. Each clock at level at least one at least doubles its input.
This handles the lowest dimension and all higher ones by the same argument.
-/
namespace TreeThree.Clocks

def F (m x : Nat) := Bound.ack (m+1) (x-3) + 3
def iter (m : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => iter m n (F m x)

theorem F_mono (m : Nat) {x y : Nat} (h : x ≤ y) : F m x ≤ F m y :=
  Nat.add_le_add_right (Bound.ack_mono_right _ (Nat.sub_le_sub_right h 3)) 3

theorem F_strict (m : Nat) {x y : Nat} (hx : 3 ≤ x) (h : x < y) : F m x < F m y :=
  Nat.add_lt_add_right (Bound.ack_strict _ (by omega : x-3 < y-3)) 3

theorem F_level {m n : Nat} (h : m ≤ n) (x : Nat) : F m x ≤ F n x :=
  Nat.add_le_add_right (Bound.ack_mono (Nat.succ_le_succ h) _) 3

theorem F_grow (m x : Nat) : x < F m x := by
  have := Bound.ack_lower (m+1) (x-3)
  unfold F
  omega

theorem F_double {m : Nat} (hm : 1 ≤ m) (x : Nat) : 2*x ≤ F m x := by
  have := Bound.ack_double (m:=m+1) (by omega) (x-3)
  unfold F
  omega

theorem F_one (x : Nat) (h : 3 ≤ x) : F 1 x = 2*x := by
  unfold F
  rw [Bound.ack_two]
  omega

theorem F_two (x : Nat) (h : 3 ≤ x) : F 2 x = 2^x := by
  unfold F
  rw [Bound.ack_three, Nat.sub_add_cancel h]

theorem F_pow {m : Nat} (hm : 2 ≤ m) (x : Nat) : 2^x ≤ F m x := by
  apply Nat.le_trans _ (F_level hm x)
  unfold F
  rw [Bound.ack_three]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem iter_zero (m x : Nat) : iter m 0 x = x := rfl
theorem iter_succ (m n x : Nat) : iter m (n+1) x = iter m n (F m x) := rfl

theorem iter_last (m n x : Nat) : iter m (n+1) x = F m (iter m n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (F m x)

theorem iter_add (m n k x : Nat) :
    iter m (n+k) x = iter m k (iter m n x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [←Nat.add_assoc, iter_last, ih, iter_last m k]

theorem iter_mono (m n : Nat) {x y : Nat} (h : x ≤ y) : iter m n x ≤ iter m n y := by
  induction n with
  | zero => exact h
  | succ n ih => rw [iter_last,iter_last]; exact F_mono _ ih

theorem iter_strict (m n : Nat) {x y : Nat} (hx : 3 ≤ x) (h : x < y) :
    iter m n x < iter m n y := by
  induction n generalizing x y with
  | zero => exact h
  | succ n ih => exact ih (Nat.le_trans hx (F_grow _ _).le) (F_strict m hx h)

theorem iter_grow (m n x : Nat) : x ≤ iter m n x := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [iter_last]; exact Nat.le_trans ih (F_grow _ _).le

theorem iter_more (m : Nat) {n k : Nat} (h : n ≤ k) (x : Nat) :
    iter m n x ≤ iter m k x := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [iter_add]
  exact iter_grow _ _ _

theorem iter_more_strict (m : Nat) {n k : Nat} (h : n < k) (x : Nat) :
    iter m n x < iter m k x := by
  apply Nat.lt_of_lt_of_le _ (iter_more m (show n+1 ≤ k from h) x)
  rw [iter_last]
  exact F_grow _ _

theorem iter_one (n x : Nat) (h : 3 ≤ x) : iter 1 n x = 2^n*x := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    rw [iter_last,F_one _ (Nat.le_trans h (iter_grow _ _ _)),ih,Nat.pow_succ,
      Nat.mul_comm (2^n) 2,Nat.mul_assoc]

theorem iter_double {m : Nat} (hm : 1 ≤ m) (n x : Nat) : 2^n*x ≤ iter m n x := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    rw [iter_last,Nat.pow_succ,Nat.mul_comm (2^n) 2,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 ih) (F_double hm _)

theorem iter_tower {m : Nat} (hm : 2 ≤ m) (n : Nat) :
    CombReplay.tower n ≤ iter m n 4 := by
  induction n with
  | zero => exact (by decide : 2 ≤ 4)
  | succ n ih =>
    rw [iter_last]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) ih) (F_pow hm _)

theorem iter_four (m n : Nat) : iter m (n+1) 4 = Bound.ack (m+2) n + 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iter_last, ih, F, Nat.add_sub_cancel, Bound.ack_succ_succ]

theorem F_iter (m x : Nat) (h : 3 ≤ x) : F (m+1) x = iter m (x-2) 4 := by
  rw [show x-2 = x-3+1 by omega,iter_four]
  rfl

theorem step_iter {m t : Nat} (fit : 2*m+1 ≤ t) :
    Layers.step m t + 3 = iter m (t-(2*m+1)) 4 + (2*m+1) := by
  unfold Layers.step
  rw [if_neg (by omega : ¬ t < 2*m+1)]
  split
  · rw [show t-(2*m+1)=0 by omega,iter_zero]; omega
  · rw [show t-(2*m+1)=t-(2*m+2)+1 by omega,iter_four]; omega

theorem step_eq {m t : Nat} (hm : 1 ≤ m) (fit : 2*m+1 ≤ t) :
    Layers.step m t = 2*m-2 + iter m (t-(2*m+1)) 4 := by
  have := step_iter fit
  omega

private theorem lePow (x : Nat) : x ≤ 2^x := by
  induction x with
  | zero => omega
  | succ x ih =>
    have := Nat.two_pow_pos x
    rw [Nat.pow_succ]
    omega

/-- At most 2x+4 doublings suffice to pay for the initial quadratic factor. -/
private theorem initial {p : Nat} (hp : 1 ≤ p) (x : Nat) :
    16*x*x ≤ iter p (x+x+4) 4 := by
  apply Nat.le_trans _ (iter_double hp _ _)
  have sq := Nat.mul_le_mul (lePow x) (lePow x)
  rw [Nat.pow_add,Nat.pow_add, Nat.mul_assoc 16 x]
  omega

/-- An additional x+5 doublings pay for both the last move and the scale factor. -/
private theorem finish {p x z : Nat} (hp : 1 ≤ p) :
    16*x*(z+2) ≤ iter p (x+5) (z+1) := by
  apply Nat.le_trans _ (iter_double hp _ _)
  have comp : 32*x ≤ 2^(x+5) := by
    rw [Nat.pow_add]
    have := lePow x
    omega
  apply Nat.le_trans _ (Nat.mul_le_mul_right (z+1) comp)
  rw [Nat.mul_assoc 16,Nat.mul_assoc 32,Nat.mul_add x z 2,Nat.mul_add x z 1]
  omega

/-- One interval between openings of new m-dimensional tuple classes consumes
at most one iteration of F m. The (m−1)-dimensional estimate is the premise. -/
theorem charge {m D t z : Nat} (hm : 2 ≤ m) (hD : 1 ≤ D) (ht : 1 ≤ t)
    (cap : z+1 ≤ iter (m-1) (m*D*t+D+1) (16*(m-1)*(m*D*t+D)*(t+1))) :
    16*m*D*(z+2) ≤ F m (16*m*D*(t+1)) := by
  let x := m*D*(t+1)
  let L := m*D*t+D
  have hp : 1 ≤ m-1 := by omega
  have hmd : m ≤ m*D := Nat.le_mul_of_pos_right _ hD
  have hd : D ≤ m*D := Nat.le_mul_of_pos_left _ (by omega)
  have mx : m*D ≤ x := Nat.le_mul_of_pos_right _ (by omega)
  have lx : L ≤ x := by unfold L x; rw [Nat.mul_succ]; omega
  have xlarge : 2 ≤ x := by omega
  have arg : 16*(m-1)*L*(t+1) ≤ 16*x*x := by
    have first : (m-1)*(t+1) ≤ x :=
      Nat.mul_le_mul_right _ (by omega : m-1 ≤ m*D)
    rw [Nat.mul_assoc 16 (m-1),Nat.mul_assoc 16, Nat.mul_assoc 16 x,
      Nat.mul_assoc (m-1), Nat.mul_comm L, ←Nat.mul_assoc (m-1)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul first lx)
  have budget : x+x+4+(L+1)+(x+5) ≤ 16*x-2 := by omega
  have clock : F m (16*m*D*(t+1)) = iter (m-1) (16*x-2) 4 := by
    rw [Nat.mul_assoc 16 m,Nat.mul_assoc 16]
    have eq := F_iter (m-1) (16*x) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at eq
    exact eq
  rw [clock, Nat.mul_assoc 16 m]
  calc
    _ ≤ 16*x*(z+2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 mx)
    _ ≤ iter (m-1) (x+5) (z+1) := finish hp
    _ ≤ iter (m-1) (x+5) (iter (m-1) (L+1) (iter (m-1) (x+x+4) 4)) :=
      iter_mono _ _ (Nat.le_trans cap (iter_mono _ _ (Nat.le_trans arg (initial hp x))))
    _ = iter (m-1) (x+x+4+(L+1)+(x+5)) 4 := by rw [iter_add _ (x+x+4+(L+1)),iter_add _ (x+x+4)]
    _ ≤ _ := iter_more _ budget _

#print axioms charge
#print axioms step_iter
end TreeThree.Clocks
