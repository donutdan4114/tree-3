import SharpFive

namespace SharpFive
open CombReplay (tower)
open TowerResidues (last)

/-- Successive tower heights agree modulo 10^k starting at height k+1. -/
theorem towerStep {k n : Nat} (le : k≤n) : tower (n+2)%10^k=tower (n+1)%10^k := by
  obtain ⟨u,h,_⟩ := consecutive n
  have ten : 2^(n+2)*5^n*u=10^k*(10^(n-k)*(4*u)) := by
    have product : 2^(n+2)*5^n*u=10^n*(4*u) := by
      rw [show 10^n=(2*5)^n from rfl,Nat.mul_pow,Nat.pow_add]
      change 2^n*4*5^n*u=_; ac_rfl
    rw [product,show 10^n=10^k*10^(n-k) by rw [←Nat.pow_add]; congr 1; omega,Nat.mul_assoc]
  rw [h,ten]; simp

theorem towerStable (k i : Nat) (hi : k+1≤i) : tower i%10^k=tower (k+1)%10^k := by
  obtain ⟨d,rfl⟩ : ∃d,i=k+1+d := ⟨i-(k+1),by omega⟩
  induction d with
  | zero => rfl
  | succ d ih =>
    have step := towerStep (k:=k) (n:=k+d) (by omega)
    rw [show k+d+2=k+1+(d+1) by omega,show k+d+1=k+1+d by omega] at step
    exact step.trans (ih (by omega))

theorem digitsStable (k i : Nat) (hi : k+1≤i) : last i%10^k=last (k+1)%10^k :=
  TowerResidues.sameLast (by have := TowerResidues.grow i; omega)
    (by have := TowerResidues.grow (k+1); omega) (towerStable _ _ hi)

theorem exactDivisibility (n : Nat) : (5^n ∣ tower (n+2)-tower (n+1)) ∧
    ¬(5^(n+1) ∣ tower (n+2)-tower (n+1)) := by
  obtain ⟨u,h,unit⟩ := consecutive n
  let t := 2^(n+2)*u
  have unit' : Unit5 t := unitMul (twoUnit _) unit
  rw [h,Nat.add_sub_cancel_left,show 2^(n+2)*5^n*u=5^n*t by dsimp [t]; ac_rfl]
  refine ⟨⟨t,rfl⟩,?_⟩
  rintro ⟨w,hw⟩
  rw [Nat.pow_succ,Nat.mul_assoc] at hw
  have := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n:=n) (by decide : 0<5)) hw
  unfold Unit5 at unit'; omega

/-- The threshold k+1 for the decimal suffix of 4*bᵢ−1 is minimal for k≥1. -/
theorem digitsChange (n : Nat) : last (n+2)%10^(n+1) ≠ last (n+1)%10^(n+1) := by
  obtain ⟨u,h,unit⟩ := consecutive n
  let t := 4*2^(n+2)*u
  have ut : Unit5 t := unitMul (unitMul (by decide : Unit5 4) (twoUnit _)) unit
  have delta : last (n+2)=last (n+1)+5^n*t := by
    unfold last; rw [h,Nat.mul_add]
    have s : 4*(2^(n+2)*5^n*u)=5^n*t := by dsimp [t]; ac_rfl
    rw [s]; have := TowerResidues.grow (n+1); omega
  intro eq
  let m := 10^(n+1)
  let a := last (n+1)
  let b := last (n+2)
  have aa := Nat.mod_add_div a m
  have bb := Nat.mod_add_div b m
  change b%m=a%m at eq
  change b=a+5^n*t at delta
  have divLe : a/m≤b/m := by
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0<10))).2
    change a/m*m≤b; rw [Nat.mul_comm]; omega
  let q := b/m-a/m
  have split : b/m=a/m+q := by dsimp [q]; omega
  rw [eq,split,Nat.mul_add] at bb
  have diff : 5^n*t=m*q := by omega
  have mf : m=5^n*(5*2^(n+1)) := by
    dsimp [m]; rw [show (10:Nat)=2*5 from rfl,Nat.mul_pow,Nat.pow_succ 5]; ac_rfl
  rw [mf,Nat.mul_assoc] at diff
  have := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n:=n) (by decide : 0<5)) diff
  rw [Nat.mul_assoc] at this
  unfold Unit5 at ut; omega

#print axioms towerStable
#print axioms digitsStable
#print axioms exactDivisibility
#print axioms digitsChange
end SharpFive
