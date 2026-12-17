import TreeThree.Agreement
import SharpFiveHundred

/-! Recover the decimal residue of the tower by using its divisibility by
2^100 to remove the factor of four in the published residue certificate. -/
namespace TreeThree.Agreement
open CombReplay (tower)

/-- The last hundred digits of the number of matching digits. -/
def residue : Nat :=
  4422568887190225094017989855389270912121282841628624570145528696872600159853338098615075353432948736

private theorem one (z : Nat) (h : (3+z%4)%4 = 0) : z%4 = 1 := by omega

private theorem recover (x : Nat) (pos : 0 < x) (div : 2^100 ∣ x)
    (cert : (4*x-1) % 10^100 =
      7690275548760900376071959421557083648485131366514498280582114787490400639413352394460301413731794943) :
    x % 10^100 = residue := by
  obtain ⟨a,e⟩ := div
  let q := (4*x-1) / 10^100
  have h : 7690275548760900376071959421557083648485131366514498280582114787490400639413352394460301413731794944 +
      10^100*q = 4*x := by
    have divEq := Nat.mod_add_div (4*x-1) (10^100)
    rw [cert] at divEq
    have z := congrArg Nat.succ divEq
    rw [Nat.succ_eq_add_one (4*x-1),Nat.sub_add_cancel (show 1 ≤ 4*x from Nat.mul_pos (by decide) pos)] at z
    rw [← Nat.succ_add] at z
    exact z
  have aux : 2^100 *
      (6066557730794537182428284478274257145279981393077608919258215544905319 + 5^100*q) =
      2^100 * (4*a) := by
    rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_left_comm (2^100) 4,←e]
    exact h
  have reduced := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2^100) aux
  have rem : q%4 = 1 := by
    have h4 := congrArg (fun i : Nat => i%4) reduced
    dsimp only at h4
    rw [Nat.add_mod,Nat.mul_mod (5^100),Nat.mul_mod 4 a] at h4
    change (3 + (1 * (q % 4)) % 4) % 4 = (0 * (a % 4)) % 4 at h4
    rw [Nat.one_mul,Nat.mod_mod,Nat.zero_mul,Nat.zero_mod] at h4
    exact one q h4
  have eq : x = residue + 10^100 * (q / 4) := by
    have qr := Nat.mod_add_div q 4
    rw [rem] at qr
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
    rw [← h, ← qr, Nat.mul_add (10^100), Nat.mul_one, ← Nat.add_assoc,
        Nat.mul_left_comm (10^100) 4, Nat.mul_add 4 residue]
    rw [qr]
    all_goals rfl
  rw [eq,Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by decide)

theorem hundredTower {n : Nat} (h : 101 ≤ n) :
    tower n % 10^100 = residue := by
  apply recover _ (by have := TowerResidues.grow n; omega) _ (SharpFive.Hundred.suffix n h)
  cases n with
  | zero => omega
  | succ n =>
    change 2^100 ∣ 2^(tower n)
    exact Nat.pow_dvd_pow 2 (by have := TowerResidues.grow n; omega)

theorem hundredCommon (r : Nat) : (TREEn.w r - 4) % 10^100 = residue := by
  rw [normal,Nat.add_sub_cancel]
  exact hundredTower (by have := index_ge (TREEn.u r); have := Optimum.large r; omega)

theorem hundredHeight (r : Nat) :
    TREEn.w r % 10^100 =
      4422568887190225094017989855389270912121282841628624570145528696872600159853338098615075353432948740 := by
  have h := hundredCommon r
  have big : 4 ≤ TREEn.w r := by rw [normal]; exact Nat.le_add_left _ _
  rw [← Nat.sub_add_cancel big, Nat.add_mod, h]
  decide

#print axioms hundredCommon
#print axioms hundredHeight
end TreeThree.Agreement
