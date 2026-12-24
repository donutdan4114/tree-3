import TreeThree.TrioNextFinal
import Mathlib.Data.Nat.Sqrt

/-! Choose the width cutoff from any certified upper bound on the remaining length. -/
namespace TreeThree.TrioNext
open QuadPhase (Trio)

def cutoff (m s : Nat) := 2*m/(s-5)+1

theorem threshold {m s : Nat} (room : 6*Nat.sqrt m + 23 ≤ s) :
    1 ≤ cutoff m s ∧ 2*cutoff m s + 7 ≤ s ∧
    m + cutoff m s * (9*cutoff m s + 5) < cutoff m s * s := by
  let h := Nat.sqrt m
  let j := 2*m/(s-5)
  have r : 6*h+18 ≤ s-5 := by unfold h; omega
  have mSmall : m ≤ h*h+2*h := by
    have a : m < (h+1)*(h+1) := Nat.lt_succ_sqrt m
    nlinarith
  have fits : j*(6*h+18) ≤ 2*m :=
    (Nat.mul_le_mul_left j r).trans (Nat.div_mul_le_self _ _)
  have a : 3*j ≤ h := by
    by_contra! bad
    have p := Nat.mul_le_mul_right (2*h+6) (show h+1 ≤ 3*j by omega)
    nlinarith
  have b : 18*cutoff m s + 5 ≤ s := by
    change 18*(j+1)+5 ≤ s
    omega
  have c : 2*m < cutoff m s*(s-5) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < s-5)).mp (Nat.lt_succ_self _)
  have d : 1 ≤ cutoff m s := Nat.succ_pos _
  refine ⟨d,by omega,?_⟩
  have e := Nat.mul_le_mul_left (cutoff m s) b
  have f := congrArg (fun x => cutoff m s*x) (show s-5+5 = s by omega)
  dsimp at f
  nlinarith

theorem adaptive {t b m : Nat} {P : Trio → Prop} {pre tail : List Trio}
    (pr : Prunable P b) (opt : Opt t P (pre++tail))
    (bound : tail.length ≤ m) (room : 6*Nat.sqrt m + 23 ≤ t+pre.length) :
    Reduced t (cutoff m (t+pre.length)) P pre tail := by
  apply reduceAt pr opt
  have h := (threshold room).2.2
  rw [List.length_append, Nat.add_mul, one_mul]
  rw [Nat.mul_add _ t pre.length] at h
  omega

#print axioms threshold
#print axioms adaptive
end TreeThree.TrioNext
