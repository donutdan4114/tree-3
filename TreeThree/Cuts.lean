import TreeThree.Clocks
import TreeThree.Tuples

/-!
Arithmetic used in moving a whole layer of combs to the end of an optimal
bad sequence. Playing two consecutive fixed-fork layers handles both the
usual case and the upper boundary at an even starting turn.
-/
namespace TreeThree.Clocks
open CombChart (Q)
open CombReplay (tower)

theorem F_tower {m : Nat} (hm : 2 ≤ m) : tower m ≤ F m 4 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero => rw [F_two 4 (by decide)]; decide
  | succ d ih =>
    rw [←Nat.add_assoc,F_iter _ _ (by decide)]
    have rise := F_pow (m:=2+d) (by omega) (F (2+d) 4)
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) ih) rise

private theorem scaled {m u j : Nat} (small : m ≤ u) (start : u ≤ j) (hu : 1 ≤ u) :
    16*m*(2*Q u j)*(j+2) ≤ 32*(Q u j)^3 := by
  have q := CombBudget.baseQ (j:=j) hu
  calc
    _ = 32*(m * Q u j * (j+2)) := by
      rw [show 32 = 16*2 by rfl]
      ac_rfl
    _ ≤ 32*(Q u j * Q u j * Q u j) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (by omega)) (by omega))
    _ = _ := by simp [Nat.pow_succ]

theorem earlySetup {u j m : Nat} (big : 4096 ≤ u) (start : u ≤ j)
    (hm : 2 ≤ m) (small : m ≤ u) :
    16*m*(2*Q u j)*(j+2) ≤ iter m (Q u j) 4 := by
  have q := CombBudget.baseQ (j:=j) (u:=u) (by omega)
  have lin := CombBudget.linear (Q u j) (by omega)
  have cub := Nat.pow_le_pow_left (show Q u j ≤ 2^(Q u j / 16) by omega) 3
  rw [← Nat.pow_mul] at cub
  have mul := Nat.mul_le_mul_left 32 cub
  rw [show 32 = 2^5 by decide,←Nat.pow_add] at mul
  apply Nat.le_trans (scaled small start (by omega))
  apply Nat.le_trans mul
  have lim := Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 5+Q u j/16*3 ≤ Q u j)
  exact Nat.le_trans lim (Nat.le_trans (Nat.le_mul_of_pos_right _ (by decide : 0<4))
    (iter_double (by omega : 1 ≤ m) _ _))

theorem lateSetup {u j m : Nat} (big : 4096 ≤ u) (late : 2^(u*u) < j)
    (hm : 2 ≤ m) (small : m ≤ u) :
    16*m*(2*Q u j)*(j+2) ≤ iter m (j/4) 4 := by
  have room := (CombBudget.compressionRoom big late).2
  have upper := CombBudget.lateBudget (u:=u*3+5) (j:=j) (by omega) (by omega)
  have eq : Q (u*3+5) j = (Q u j)^3 * (j+3)^5 := by
    rw [Q, Q, Nat.pow_add, Nat.pow_mul]
  have boost : 32 ≤ 4*(j+3)^5 := by
    have h := Nat.pow_le_pow_left (show 2 ≤ j+3 by omega) 5
    omega
  apply Nat.le_trans (scaled small (by omega : u ≤ j) (by omega))
  apply Nat.le_trans _ (Nat.le_trans upper (iter_tower hm _))
  rw [eq]
  calc
    _ ≤ (4*(j+3)^5)*(Q u j)^3 := Nat.mul_le_mul_right _ boost
    _ = _ := by ac_rfl

/-- The label bound at a hypothetically early cut is small relative to a
tower whose height is just one quarter of the starting turn. -/
theorem indexSmall {u j : Nat} (big : 4096 ≤ u) (early : j ≤ 2^(u*u)) :
    2*Q u j+3 ≤ tower (u/4) := by
  have large : u ≤ u*u := Nat.le_mul_of_pos_right _ (by omega)
  have lo := Nat.pow_le_pow_right (by decide : 0<2) (show 2 ≤ u*u by omega)
  have base : j+3 ≤ 2^(u*u+1) := by rw [Nat.pow_succ]; omega
  have qcap : Q u j ≤ 2^((u*u+1)*u) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left base _
  have qlow := CombBudget.baseQ (j:=j) (u:=u) (by omega)
  have lim : 2*Q u j+3 ≤ 2^((u*u+1)*u+2) := by
    rw [Nat.pow_add]
    omega
  have lin := CombBudget.linear u big
  have cub := Nat.pow_le_pow_left (show u+2 ≤ 2^(u/16) by omega) 3
  rw [←Nat.pow_mul] at cub
  have poly : (u*u+1)*u+2 ≤ (u+2)^3 := by
    simp [Nat.pow_succ,Nat.mul_add,Nat.add_mul]
    omega
  have index := Nat.le_trans (Nat.le_trans poly cub)
    (Nat.pow_le_pow_right (by decide : 0<2) (show u/16*3 ≤ u/4 by omega))
  have high := CombBudget.doubleExp (u/4-1)
  rw [show u/4-1+1 = u/4 by omega] at high
  exact Nat.le_trans lim (Nat.le_trans (Nat.pow_le_pow_right (by decide) index) high)

/-- After the (m+1)-fork layer, even if just one unit of excess budget
was available initially, there is room for many m-level iterations. -/
theorem layerRoom {u m : Nat} (big : 4096 ≤ u) (hm : 3 ≤ m)
    (fit : 2*m+4 ≤ u) :
    2*m + tower (u/4) ≤ Layers.step (m+1) u := by
  let d := u-(2*(m+1)+1)
  have pos : 1 ≤ d := by unfold d; omega
  have first : tower (m+1) ≤ iter (m+1) d 4 :=
    Nat.le_trans (F_tower (by omega : 2 ≤ m+1)) (iter_more (m+1) pos 4)
  have other : tower d ≤ iter (m+1) d 4 := iter_tower (by omega) _
  have cap : tower (u/4) ≤ iter (m+1) d 4 := by
    by_cases h : u/4 ≤ m+1
    · exact Nat.le_trans (CombBudget.mono h) first
    · exact Nat.le_trans (CombBudget.mono (by unfold d; omega : u/4 ≤ d)) other
  rw [step_eq (by omega : 1 ≤ m+1) (by omega : 2*(m+1)+1 ≤ u)]
  unfold d at cap
  omega

theorem earlyFinish {u j m : Nat} (big : 4096 ≤ u) (early : j ≤ 2^(u*u))
    (hm : 3 ≤ m) (fit : 2*m+4 ≤ u) :
    iter m (2*Q u j+1) 4 < Layers.step m (Layers.step (m+1) u) := by
  have room := layerRoom big hm fit
  have small := indexSmall big early
  rw [step_eq (by omega : 1 ≤ m) (by omega : 2*m+1 ≤ Layers.step (m+1) u)]
  apply Nat.lt_of_lt_of_le _ (Nat.le_add_left _ _)
  exact iter_more_strict _ (by omega) _

theorem lateFinish {u j m k g : Nat} (big : 4096 ≤ u) (late : 2^(u*u) < j)
    (hm : 3 ≤ m) (small : m ≤ u) (fund : 32*k ≤ g) (size : j ≤ g + 2*u) :
    iter m (j/4+j+k+1) 4 < Layers.step m (j+g) := by
  have room := (CombBudget.compressionRoom big late).2
  rw [step_eq (by omega : 1 ≤ m) (by omega : 2*m+1 ≤ j+g)]
  apply Nat.lt_of_lt_of_le _ (Nat.le_add_left _ _)
  exact iter_more_strict _ (by omega) _

/-- A surviving higher layer after the first move has two zero runs.
After deletion its first free-coordinate budget is one. -/
theorem oddStart {m : Nat} {xs : List (List Nat)} (dim : ∀ x ∈ xs, x.length=m)
    (ok : TreeResearch.Legal CombReplay.fits List.sum 1 xs) :
    2*m+4+xs.length ≤ 2*m + F m 3 := by
  have lim := GeneralLex.sharp m 0 xs dim ok
  change 2*m+4+xs.length ≤ 2*m + (Bound.ack (m+1) 0 + 3)
  omega

/-- At an odd initial turn 2m+3, an m-fork opening is inferior if the
next m-fork term appears by the indicated turn and its suffix fits one
unrestricted m-dimensional class plus 2j lower-dimensional ones. -/
theorem oddFinish {m j : Nat} (hm : 64 ≤ m) (bound : j ≤ 2*m + F m 3) :
    iter m 2 (16*m*(2*j)*(j+2)) < Layers.step m (2*m+4) := by
  let M := F m 3
  have eq : M = F (m-1) 4 := by
    have h := F_iter (m-1) 3 (by decide)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h
    exact h
  have towerM : tower (m-1) ≤ M := eq.symm ▸ F_tower (by omega)
  have big : 4096 ≤ M := Nat.le_trans (by decide : 4096 ≤ tower 3)
    (Nat.le_trans (CombBudget.mono (by omega : 3 ≤ m-1)) towerM)
  have grow := TowerResidues.grow (m-1)
  change j ≤ 2*m + M at bound
  have lin := CombBudget.linear M big
  have poly : 16*m*(2*j)*(j+2) ≤ 2^(M-1) := by
    have cap := Nat.pow_le_pow_left (show 16*M+32 ≤ 2^(M/16) from lin) 3
    rw [←Nat.pow_mul] at cap
    apply Nat.le_trans _ (Nat.le_trans cap (Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : M/16*3 ≤ M-1)))
    rw [show (16*M+32)^3 = (16*M+32)*(16*M+32)*(16*M+32) by simp [Nat.pow_succ]]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have low : 3 ≤ 2^(M-1) := Nat.le_trans (by decide : 3 ≤ 2^2)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have more : 2^(M-1) < 2^M := by
    have pw := Nat.pow_succ 2 (M-1)
    rw [Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ M)] at pw
    omega
  have up : F m 4 = F (m-1) M := by
    have h := F_iter (m-1) 4 (by decide)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h
    rw [eq]
    exact h
  have lt : 2^(M-1) < F m 4 := by
    rw [up]
    exact Nat.lt_of_lt_of_le more (F_pow (by omega) _)
  have comp := Nat.lt_of_le_of_lt (iter_mono m 2 poly) (iter_strict m 2 low lt)
  rw [step_eq (by omega : 1 ≤ m) (by omega : 2*m+1 ≤ 2*m+4),
    show 2*m+4-(2*m+1)=3 by omega]
  exact Nat.lt_of_lt_of_le comp (Nat.le_add_left _ _)

#print axioms oddStart
#print axioms oddFinish
#print axioms earlySetup
#print axioms lateSetup
#print axioms earlyFinish
#print axioms lateFinish
end TreeThree.Clocks
