import CombBudget
import SortedSupply

namespace OuterReserveBudget
open SortedSupply (E)
open CombReplay (tower)

theorem expLinear {x : Nat} (big : 4096≤x) : 16*x+32≤2^x :=
  Nat.le_trans (CombBudget.linear x big) (Nat.pow_le_pow_right (by decide) (by omega))

theorem baseLE (n v : Nat) : v≤E n v := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [SortedSupply.expStep]
    exact Nat.le_trans ih (Nat.le_of_lt Nat.lt_two_pow_self)

theorem levels {v n : Nat} (start : v≤tower n) (k : Nat) : E k v≤tower (n+k) := by
  induction k with
  | zero => exact start
  | succ k ih =>
    rw [SortedSupply.expStep]
    exact Nat.pow_le_pow_right (by decide) ih

/-- Quadratic overhead on a single exponent fits one further exponent. -/
theorem square {x : Nat} (big : 4096≤x) : (x+2)^2≤2^x := by
  have lin := CombBudget.linear x big
  have sq := Nat.pow_le_pow_left (by omega : x+2≤2^(x/16)) 2
  rw [←Nat.pow_mul] at sq
  exact Nat.le_trans sq (Nat.pow_le_pow_right (by decide) (by omega))

theorem charts {v : Nat} (big : 4096≤v) :
    let V := (v+1)^(v+1)
    let Z := (2*v+1)^(v+1)
    let M := 4^(V+1)
    (M+1)*Z≤E 4 v ∧ 16^(Z+1)≤E 4 v := by
  intro V Z M
  let U := E 2 v
  have vu := baseLE 2 v
  have ub : 4096≤U := by dsimp [U]; omega
  have z : Z≤U := by
    have lin := expLinear big
    have first := Nat.pow_le_pow_left (by omega : 2*v+1≤2^v) (v+1)
    rw [←Nat.pow_mul] at first
    have q := square big
    have lo : v*(v+1)≤(v+2)^2 := by simp [Nat.pow_succ,Nat.mul_add,Nat.add_mul]; omega
    exact Nat.le_trans first (Nat.pow_le_pow_right (by decide) (Nat.le_trans lo q))
  have small : V≤U := Nat.le_trans (Nat.pow_le_pow_left (by omega : v+1≤2*v+1) _) z
  have bound := expLinear ub
  have m : M=2^(2*(V+1)) := (Nat.pow_mul 2 2 (V+1)).symm
  have positive := Nat.two_pow_pos (2*(V+1))
  have zexp : Z≤2^U := by omega
  have mexp : M+1≤2^(2*(V+1)+1) := by rw [m,Nat.pow_succ]; omega
  have product := Nat.mul_le_mul mexp zexp
  rw [←Nat.pow_add] at product
  constructor
  · exact Nat.le_trans product (Nat.pow_le_pow_right (by decide) (by omega : 2*(V+1)+1+U≤2^U))
  · change (2^4)^(Z+1)≤2^(2^U)
    rw [←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem refined {v K0 D0 : Nat} (big : 4096≤v) (hk : K0≤E 4 v) (hd : D0≤E 4 v) :
    K0*(4*v+258)^D0≤E 6 v := by
  let U := E 4 v
  have vu : v≤U := baseLE _ _
  have ub : 4096≤U := by omega
  have lin := expLinear ub
  change K0≤U at hk; change D0≤U at hd
  have k : K0≤2^U := by omega
  have base : 4*v+258≤2^U := by omega
  have pw := Nat.pow_le_pow_left base D0
  rw [←Nat.pow_mul] at pw
  have cap := Nat.mul_le_mul k pw
  rw [←Nat.pow_add] at cap
  have q := square ub
  have t := Nat.mul_le_mul_left U hd
  have sq : U+U*U≤(U+2)^2 := by simp [Nat.pow_succ,Nat.mul_add,Nat.add_mul]; omega
  exact Nat.le_trans cap (Nat.pow_le_pow_right (by decide) (by omega : U+U*D0≤2^U))

/-- At a large cut, fixed-height iterated exponentials are reached before
the triple clock whose input is the pruning reserve. -/
theorem clock {v g d K : Nat} (big : 4096≤v) (outside : v-4≤g)
    (width : 2*d+1≤v) (labels : K≤E 7 v) :
    v+2+K+2*d+2≤(2*d+5)+tower (v+g-(2*d+5)+1)-3 := by
  let U := E 7 v
  have vu : v≤U := baseLE _ _
  have ub : 4096≤U := by omega
  have lin := expLinear ub
  change K≤U at labels
  have cap : v+2+K+2*d+2≤E 8 v := by
    rw [show 8=7+1 by decide,SortedSupply.expStep]; change _≤2^U; omega
  have index := TowerResidues.grow (v-18)
  have growth := CombBudget.linear v big
  have more := Nat.pow_le_pow_right (by decide : 0<2)
    (show v/16≤tower (v-18) by omega)
  have hbase : v≤tower (v-17) := by
    rw [show v-17=(v-18)+1 by omega]; change v≤2^(tower (v-18)); omega
  have it := levels hbase 8
  have rem := CombBudget.mono (by omega : v-17+8≤v+g-(2*d+5)+1)
  omega

#print axioms charts
#print axioms refined
#print axioms clock
end OuterReserveBudget
