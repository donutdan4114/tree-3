import TowerResidues

/-! Exact divisibility of consecutive differences of b₀=2, bₙ₊₁=2^bₙ.
The only prime-specific input is arithmetic modulo 5 and 25. -/
namespace SharpFive
open CombReplay (tower)
open TowerResidues (last)

abbrev Unit5 (u : Nat) := u%5≠0

theorem unitMul {a b : Nat} (ha : Unit5 a) (hb : Unit5 b) : Unit5 (a*b) := by
  have table : ∀x y : Fin 5, x.val≠0 → y.val≠0 → x.val*y.val%5≠0 := by decide
  change (a*b)%5≠0; rw [Nat.mul_mod]
  exact table ⟨a%5,Nat.mod_lt _ (by decide)⟩ ⟨b%5,Nat.mod_lt _ (by decide)⟩ ha hb

theorem twoUnit (n : Nat) : Unit5 (2^n) := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; exact unitMul ih (by decide)

def geom (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 1+x*geom x n

theorem geomFactor (a n : Nat) : (1+a)^n=1+a*geom (1+a) n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [Nat.pow_succ,ih,geom,Nat.add_mul,Nat.one_mul,Nat.mul_add a 1,Nat.mul_one]
    rw [show a*geom (1+a) n*(1+a)=a*((1+a)*geom (1+a) n) by ac_rfl]
    omega

theorem geomResidue (m x n : Nat) : geom x n%m=geom (x%m) n%m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [geom]
    rw [Nat.add_mod 1 _ m,Nat.add_mod 1 ((x%m)*_) m,Nat.mul_mod x _ m,Nat.mul_mod (x%m) _ m,Nat.mod_mod,ih]
    simp only [Nat.mod_mod,Nat.mul_mod_mod]

theorem geomUnit (x n : Nat) (hx : x%5=1) : geom x n%5=n%5 := by
  rw [geomResidue,hx]
  have eq : geom 1 n=n := by induction n with
    | zero => rfl
    | succ n ih => simp [geom,ih,Nat.add_comm]
  rw [eq]

theorem geomFive (x : Nat) (hx : x%5=1) : ∃ u, geom x 5=5*u ∧ Unit5 u := by
  have r : x%25=1 ∨ x%25=6 ∨ x%25=11 ∨ x%25=16 ∨ x%25=21 := by omega
  have eq : geom x 5%25=5 := by
    rw [geomResidue]
    rcases r with h|h|h|h|h <;> rw [h] <;> decide
  exact ⟨geom x 5/5,by omega,by unfold Unit5; omega⟩

/-- The coefficient of 5ⁿ⁺¹ in 16^(5^n)−1 is a 5-adic unit. -/
theorem basis (n : Nat) : ∃ u, 16^(5^n)=1+5^(n+1)*u ∧ Unit5 u := by
  induction n with
  | zero => exact ⟨3,by decide,by decide⟩
  | succ n ih =>
    obtain ⟨u,hu,uu⟩ := ih
    have modOne : (1+5^(n+1)*u)%5=1 := by rw [Nat.pow_succ]; rw [show 5^n*5*u=5*(5^n*u) by ac_rfl]; omega
    obtain ⟨z,ez,uz⟩ := geomFive _ modOne
    refine ⟨u*z,?_,unitMul uu uz⟩
    rw [Nat.pow_succ 5 n, Nat.pow_mul,hu,geomFactor,ez,Nat.pow_succ 5 (n+1)]
    ac_rfl

/-- A simultaneous exact five-primary factor and an explicit binary factor. -/
theorem consecutive (n : Nat) :
    ∃ u, tower (n+2)=tower (n+1)+2^(n+2)*5^n*u ∧ Unit5 u := by
  induction n with
  | zero => exact ⟨3,by decide,by decide⟩
  | succ n ih =>
    obtain ⟨u,h,uUnit⟩ := ih
    obtain ⟨a,ha,aUnit⟩ := basis n
    let t := 2^n*u
    have tUnit : Unit5 t := unitMul (twoUnit n) uUnit
    let H := 1+5^(n+1)*a
    have hmod : H%5=1 := by dsimp [H]; rw [Nat.pow_succ,show 5^n*5*a=5*(5^n*a) by ac_rfl]; omega
    have gUnit : Unit5 (geom H t) := by change geom H t%5≠0; rw [geomUnit _ _ hmod]; exact tUnit
    have e : 2^(n+2)*5^n*u=4*(5^n*t) := by
      dsimp [t]; rw [Nat.pow_add]; change 2^n*4*5^n*u=_; ac_rfl
    have power : 2^(2^(n+2)*5^n*u)=1+5^(n+1)*(a*geom H t) := by
      rw [e,Nat.pow_mul,Nat.pow_mul]; change (16^(5^n))^t=_
      rw [ha,geomFactor]; dsimp [H]; ac_rfl
    let offset := tower (n+1)-(n+3)
    have lim := TowerResidues.grow (n+1)
    have split : tower (n+1)=n+3+offset := by dsimp [offset]; omega
    have carry : tower (n+2)=2^(n+3)*2^offset := by
      change 2^(tower (n+1))=_; rw [split,Nat.pow_add]
    refine ⟨2^offset*(a*geom H t),?_,unitMul (twoUnit offset) (unitMul aUnit gUnit)⟩
    change 2^(tower (n+2))=tower (n+2)+2^(n+3)*5^(n+1)*(2^offset*(a*geom H t))
    conv => lhs; rw [h,Nat.pow_add,power]
    change tower (n+2)*(1+5^(n+1)*(a*geom H t))=_
    rw [Nat.mul_add,Nat.mul_one]; apply congrArg (tower (n+2)+·)
    rw [carry]; ac_rfl

/-- v₅(0) is assigned zero to make the function total. -/
def v5 (n : Nat) : Nat :=
  if h : 0<n ∧ n%5=0 then v5 (n/5)+1 else 0
termination_by n
decreasing_by exact Nat.div_lt_self h.1 (by decide)

theorem exactV {u : Nat} (unit : Unit5 u) (k : Nat) : v5 (5^k*u)=k := by
  induction k with
  | zero => rw [Nat.pow_zero,Nat.one_mul,v5,dif_neg (fun h => unit h.2)]
  | succ k ih =>
    have up : 0<u := by unfold Unit5 at unit; omega
    have pos := Nat.mul_pos (Nat.pow_pos (n:=k) (by decide : 0<5)) up
    rw [Nat.pow_succ,show 5^k*5*u=5*(5^k*u) by ac_rfl,v5]
    rw [dif_pos ⟨Nat.mul_pos (by decide : 0<5) pos,by omega⟩,Nat.mul_div_cancel_left _ (by decide : 0<5),ih]

theorem valuation (i : Nat) (hi : 1≤i) : v5 (tower (i+1)-tower i)=i-1 := by
  obtain ⟨n,rfl⟩ : ∃n,i=n+1 := ⟨i-1,by omega⟩
  obtain ⟨u,h,unit⟩ := consecutive n
  rw [h,Nat.add_sub_cancel_left,show 2^(n+2)*5^n*u=5^n*(2^(n+2)*u) by ac_rfl]
  exact exactV (unitMul (twoUnit _) unit) n

#print axioms valuation
end SharpFive
