import CombReplay
import MinimalBad

namespace TowerResidues
open CombReplay (tower)

def Period (m a p : Nat) := 2^(a+p)%m=2^a%m

theorem shift {x y m : Nat} (h : 2^x%m=2^y%m) (s : Nat) :
    2^(x+s)%m=2^(y+s)%m := by
  simp only [Nat.pow_add]
  rw [Nat.mul_mod,Nat.mul_mod (2^y),h]

theorem periodExists (m : Nat) (hm : 2≤m) :
    ∃ a p, a<m ∧ 0<p ∧ p<m ∧ Period m a p := by
  by_cases zero : ∃ a, a<m ∧ 2^a%m=0
  · obtain ⟨a,small,h⟩ := zero
    refine ⟨a,1,small,by omega,by omega,?_⟩
    simp [Period,Nat.pow_succ,Nat.mul_mod _ 2 m,h]
  · let f (i : Nat) := 2^i%m-1
    have pos (i : Nat) (hi : i<m) : 0<2^i%m := by
      by_cases eq : 2^i%m=0
      · exact False.elim (zero ⟨i,hi,eq⟩)
      · omega
    obtain ⟨i,j,lt,le,eq⟩ := MinimalBad.pigeon (m-1) f (by
      intro i hi
      have := Nat.mod_lt (2^i) (by omega : 0<m)
      have := pos i (by omega)
      dsimp [f]; omega)
    have := pos i (by omega)
    have := pos j (by omega)
    refine ⟨i,j-i,by omega,by omega,by omega,?_⟩
    unfold Period
    rw [show i+(j-i)=j by omega]
    dsimp [f] at eq
    omega

theorem cycleFrom {m a p x : Nat} (per : Period m a p) (xa : a≤x) (k : Nat) :
    2^(x+p*k)%m=2^x%m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step := shift per (x+p*k-a)
    have size : a≤x+p*k := by omega
    rw [show (a+p)+(x+p*k-a)=x+p*(k+1) by rw [Nat.mul_succ]; omega,
        show a+(x+p*k-a)=x+p*k by omega] at step
    exact step.trans ih

theorem reduce {m a p x y : Nat} (per : Period m a p) (hx : a≤x) (hy : a≤y)
    (eq : x%p=y%p) : 2^x%m=2^y%m := by
  have X := Nat.mod_add_div x p
  have Y := Nat.mod_add_div y p
  have c : x+p*(y/p)=y+p*(x/p) := by omega
  exact (cycleFrom per hx (y/p)).symm.trans (c ▸ cycleFrom per hy (x/p))

theorem grow (n : Nat) : n+2≤tower n := by
  have powLarge (i : Nat) : i+1≤2^i := by
    induction i with
    | zero => decide
    | succ i ih => rw [Nat.pow_succ]; omega
  induction n with
  | zero => decide
  | succ n ih => change n+1+2≤2^(tower n); have := powLarge (tower n); omega

/-- A uniform (deliberately loose) effective stabilization height for every modulus. -/
theorem stable (m : Nat) (hm : 0<m) (i j : Nat) (hi : m≤i) (hj : m≤j) :
    tower i%m=tower j%m := by
  induction m using Nat.strongRecOn generalizing i j with
  | ind m ih =>
    by_cases small : m=1
    · rw [small,Nat.mod_one,Nat.mod_one]
    obtain ⟨a,p,am,pp,pm,per⟩ := periodExists m (by omega)
    cases i with
    | zero => omega
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        exact reduce per (by have := grow i; omega) (by have := grow j; omega)
          (ih p pm pp i j (by omega) (by omega))

def last (n : Nat) := 4*tower n-1

theorem sameLast {x y m : Nat} (hx : 0<x) (hy : 0<y) (eq : x%m=y%m) :
    (4*x-1)%m=(4*y-1)%m := by
  have X := Nat.mod_add_div x m
  have Y := Nat.mod_add_div y m
  have c : 4*x-1+m*(4*(y/m))=4*y-1+m*(4*(x/m)) := by
    rw [show m*(4*(y/m))=4*(m*(y/m)) by rw [Nat.mul_left_comm],
        show m*(4*(x/m))=4*(m*(x/m)) by rw [Nat.mul_left_comm]]
    omega
  have := congrArg (·%m) c
  simpa using this

theorem stableLast (m : Nat) (hm : 0<m) (i j : Nat) (hi : m≤i) (hj : m≤j) :
    last i%m=last j%m := sameLast (by have := grow i; omega)
      (by have := grow j; omega) (stable m hm i j hi hj)

theorem determinateDigits {w L k : Nat} (identity : L=last (w-3)) (fund : 10^k+3≤w) :
    L%10^k=last (10^k)%10^k := by
  rw [identity]
  exact stableLast _ (Nat.pow_pos (by decide : 0<10)) _ _ (by omega) (by omega)

theorem factors (n : Nat) : ∃ u v, 1<u ∧ 1<v ∧ u*v=last (n+2) := by
  obtain ⟨k,hk,e⟩ := CombReplay.towerMultiple n
  let z := 2^(2*k+1)
  have square : z*z=4*tower (n+2) := by
    change 2^(2*k+1)*2^(2*k+1)=4*2^(tower (n+1))
    rw [←Nat.pow_add,e,show (2*k+1)+(2*k+1)=2+4*k by omega,Nat.pow_add]
  have size : 2<z := by
    have b := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤2*k+1)
    dsimp [z]; omega
  refine ⟨z-1,z+1,by omega,by omega,?_⟩
  unfold last
  rw [←square,Nat.mul_add,Nat.mul_one,Nat.sub_mul,Nat.one_mul]
  have zz := Nat.mul_le_mul_left z (by omega : 1≤z)
  simp only [Nat.mul_one] at zz
  omega

theorem fourPow (n : Nat) : 4^n%3=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

theorem threeDivides (n : Nat) : 3 ∣ last (n+2) := by
  obtain ⟨k,_,e⟩ := CombReplay.towerMultiple n
  have pow : 4*tower (n+2)=4^(2*k+1) := by
    change 4*2^(tower (n+1))=4^(2*k+1)
    rw [e,Nat.pow_succ,show 4^(2*k)=(2^2)^(2*k) by rfl,←Nat.pow_mul]
    rw [show 2*(2*k)=4*k by omega,Nat.mul_comm]
  have h := fourPow (2*k+1)
  rw [←pow] at h
  apply Nat.dvd_of_mod_eq_zero
  unfold last
  have := grow (n+2)
  omega

#print axioms stableLast
#print axioms determinateDigits
#print axioms factors
#print axioms threeDivides
end TowerResidues
