import CombChart
namespace CombBudget
open CombReplay (tower)
open CombChart (Q)

theorem linear (n : Nat) (big : 4096≤n) : 16*n+32≤2^(n/16) := by
  have g (k : Nat) : 16*(16*(k+16+1))+32≤2^(k+16) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show k+1+16=(k+16)+1 by omega,Nat.pow_succ 2]; omega
  have h := g (n/16-16)
  rw [show n/16-16+16=n/16 by omega] at h; omega

theorem towerStep (k : Nat) : tower k<tower (k+1) := by
  have go (z : Nat) : z<2^z := by
    induction z with
    | zero => decide
    | succ z ih => rw [Nat.pow_succ 2]; omega
  exact go _

theorem mono {k j : Nat} (le : k≤j) : tower k≤tower j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => exact Nat.le_trans ih (Nat.le_of_lt (towerStep _))

theorem doubleExp (n : Nat) : 2^(2^(n+1))≤tower (n+1) := by
  apply Nat.pow_le_pow_right (by decide)
  cases n with
  | zero => decide
  | succ n => exact Nat.pow_le_pow_right (by decide) (TowerResidues.grow n)

theorem baseQ {u j : Nat} (bu : 1≤u) : j+3≤Q u j := by
  simpa [Q] using Nat.pow_le_pow_right (by omega : 0<j+3) bu

theorem beforeCut {u j : Nat} (big : 4096≤u) (early : j≤2^(u*u)) :
    Q u j+Q u j+3≤tower (u-7) := by
  let A := u*u
  have uA : u≤A := Nat.le_mul_of_pos_right _ (by omega)
  have lo := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤A by omega)
  have base : j+3≤2^(A+1) := by rw [Nat.pow_succ]; change j≤2^A at early; omega
  have pw := Nat.pow_le_pow_left base u
  rw [←Nat.pow_mul] at pw
  have pos := Nat.two_pow_pos ((A+1)*u)
  have qlarge := baseQ (j:=j) (by omega : 1≤u)
  have qcap : Q u j+Q u j+3≤2^((A+1)*u+2) := by
    change Q u j≤_ at pw
    rw [Nat.pow_add]; simp; omega
  have ucap := linear u big
  have cube := Nat.pow_le_pow_left (by omega : u+2≤2^(u/16)) 3
  rw [←Nat.pow_mul] at cube
  have term : (A+1)*u+2≤(u+2)^3 := by
    simp [A,Nat.pow_succ,Nat.mul_add,Nat.add_mul]; omega
  have expon := Nat.le_trans (Nat.le_trans term cube) (Nat.pow_le_pow_right (by decide : 0<2) (by omega : u/16*3≤u-8+1))
  have h := doubleExp (u-8)
  rw [show u-8+1=u-7 by omega] at h expon
  exact Nat.le_trans qcap (Nat.le_trans (Nat.pow_le_pow_right (by decide) expon) h)

theorem lateBudget {u j : Nat} (big : 4096≤u) (late : u≤j) : 4*Q u j≤tower (j/4) := by
  have lin := linear j (by omega)
  have a := Nat.pow_le_pow_left (by omega : j+3≤2^(j/16)) u
  rw [←Nat.pow_mul] at a
  change Q u j≤_ at a
  have q := Nat.mul_le_mul_left 4 a
  have e : 4*2^(j/16*u)=2^(j/16*u+2) := by rw [Nat.pow_add]; simp [Nat.mul_comm]
  rw [e] at q
  have prod := Nat.mul_le_mul (by omega : j/16≤j) late
  have sq := Nat.pow_le_pow_left (by omega : j+2≤2^(j/16)) 2
  rw [←Nat.pow_mul] at sq
  have easy : j*j+2≤(j+2)^2 := by simp [Nat.pow_succ,Nat.add_mul,Nat.mul_add]; omega
  have end_ := Nat.le_trans (Nat.le_trans easy sq) (Nat.pow_le_pow_right (by decide : 0<2) (by omega : j/16*2≤j/4-1+1))
  have h := doubleExp (j/4-1)
  rw [show j/4-1+1=j/4 by omega] at h end_
  exact Nat.le_trans q (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : j/16*u+2≤2^(j/4))) h)

theorem compressionRoom {u j : Nat} (big : 4096≤u) (late : 2^(u*u)<j) :
    1024*(8*u+2)^u≤j ∧ 16*u+32≤j := by
  have lin := linear u big
  have cap := Nat.pow_le_pow_left (by omega : 8*u+2≤2^(u/16)) u
  rw [←Nat.pow_mul] at cap
  have mult := Nat.mul_le_mul_left 1024 cap
  have eq : 1024*2^(u/16*u)=2^(u/16*u+10) := by rw [Nat.pow_add]; simp [Nat.mul_comm]
  rw [eq] at mult
  have gap := Nat.mul_le_mul_right u (by omega : u/16+1≤u)
  rw [Nat.add_mul,Nat.one_mul] at gap
  have next := Nat.pow_le_pow_right (by decide : 0<2) (by omega : u/16*u+10≤u*u)
  have u2 : u≤u*u := Nat.le_mul_of_pos_right _ (by omega)
  have next' := Nat.pow_le_pow_right (by decide : 0<2) (show u/16≤u*u by omega)
  omega

end CombBudget
