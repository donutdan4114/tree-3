import TreeThree.HyperTag

/-! Replay cost for one level. Bounding both spike arities by 147
allows the same cost multiplier through depth 144. A variable depth
bounded by n uses the multiplier 2^n. -/
namespace TreeThree.Hyper
open FundingShapes (Bi)
open DiagonalNext (spikeSize)

def tax (d : Nat) (t : Bi) (e : Nat) := (gate d t).nodes.length + 10 + 2*e

theorem cheapWide {d e : Nat} {t : Bi} (bound : d ≤ 144)
    (room : t.nodes.length ≤ 3*e) (positive : 3 ≤ e) :
    tax d t e ≤ 65536*e := by
  cases d with
  | zero => rw [tax,gate]; omega
  | succ d =>
    rw [tax,gate,spikeSize,spikeSize]
    have cap : d+4 ≤ 147 := by omega
    have := Nat.mul_le_mul cap (Nat.add_le_add_right (Nat.mul_le_mul cap room) 1)
    omega

theorem cheap {d e : Nat} {t : Bi} (bound : d ≤ 100)
    (room : t.nodes.length ≤ 3*e) (positive : 3 ≤ e) :
    tax d t e ≤ 65536*e := cheapWide (by omega) room positive

theorem roomy (d : Nat) (t : Bi) (e : Nat) :
    (stop d t).nodes.length ≤ 3 * tax d t e := by
  rw [stop,spikeSize,spikeSize,tax]
  omega

theorem smallTax (d : Nat) (t : Bi) (e : Nat) : 3 ≤ tax d t e := by
  unfold tax
  omega

theorem atSeed (d : Nat) :
    tax (d+1) (EChain.tag 2) 3 = 3*(d+4)*(d+4)+(d+4)+17 := by
  rw [tax,gate,spikeSize,spikeSize,EChain.tagSize]
  rw [Nat.mul_add,Nat.mul_one,show (2:Nat)+1=3 from rfl,
    Nat.mul_comm (d+4) 3,←Nat.mul_assoc (d+4) 3,Nat.mul_comm (d+4) 3]

private theorem double {r : Nat} (fit : 2 ≤ r) :
    (r+1)*((r+1)*3+1)+17 ≤ (r*(r*3+1)+17)*2 := by
  have : r*6 ≤ r*(r*3) := Nat.mul_le_mul_left r (by omega)
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
  omega

private theorem quadratic {n : Nat} (lo : 20 ≤ n) :
    (n+3)*((n+3)*3+1)+17 ≤ 2^n := by
  induction n,lo using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    rw [Nat.pow_succ,show n+1+3=n+3+1 by omega]
    exact (double (by omega)).trans (Nat.mul_le_mul_right 2 ih)

theorem scalable {d e n : Nat} {t : Bi} (lo : 20 ≤ n) (bound : d ≤ n)
    (room : t.nodes.length ≤ 3*e) (positive : 3 ≤ e) :
    tax d t e ≤ 2^n * e := by
  apply Nat.le_trans _ (Nat.mul_le_mul_right e (quadratic lo))
  cases d with
  | zero =>
    rw [tax,gate,Nat.add_mul]
    omega
  | succ d =>
    rw [tax,gate,spikeSize,spikeSize]
    have le : d+4 ≤ n+3 := by omega
    have step : (d+4)*t.nodes.length+1 ≤ ((n+3)*3+1)*e := by
      rw [Nat.add_mul ((n+3)*3) 1 e,Nat.one_mul,Nat.mul_assoc]
      exact Nat.add_le_add (Nat.mul_le_mul le room) (by omega)
    rw [Nat.add_mul _ 17,Nat.mul_assoc (n+3)]
    have := Nat.mul_le_mul le step
    omega

theorem seedCap (n : Nat) (lo : 20 ≤ n) : tax n (EChain.tag 2) 3 ≤ 2^n := by
  cases n with
  | zero => omega
  | succ d =>
    rw [tax,gate,spikeSize,spikeSize,EChain.tagSize]
    have h := quadratic lo
    rw [show d+1+3=d+4 by omega] at h
    exact h

theorem seedPos (n : Nat) : 1 ≤ tax n (EChain.tag 2) 3 :=
  (by decide : 1 ≤ 3).trans (smallTax ..)

#print axioms scalable
#print axioms seedCap
#print axioms seedPos
#print axioms cheapWide
#print axioms cheap
#print axioms roomy
#print axioms smallTax
#print axioms atSeed
end TreeThree.Hyper
