import TreeThree.FanLift

/-! The child-state markers use one smaller exponent block. The initial
list and the three marker steps each consume at most one factor of the
base. The fixed-length header is charged separately to the replay rate. -/
namespace TreeThree.FanCut
open NativeComb (Mono)
variable {d h u m n a L : Nat} {Ts : Fin m → Mono}

def charge (h u : Nat) := (10*h+2)^(6*u)

theorem chargeBase (_hd : 7 ≤ d) (large : 1000*d ≤ h) (pos : 1 ≤ u) :
    (D d 1).nodes.length ≤ charge h u := by
  apply (dSize d 1).trans
  exact (show 1+2*d ≤ (10*h+2)^1 by rw [pow_one]; omega).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

private theorem joinCharge (large : 1000*d ≤ h) (md : m ≤ d) (lp : 1 ≤ L)
    (fit : ∀ i, (Ts i).nodes.length ≤ L) :
    (baseJoin d Ts).nodes.length ≤ (10*h+2)*L := by
  apply (baseSize d fit).trans
  have p := (dSize d 1).trans (Nat.le_mul_of_pos_right _ lp)
  have r := Nat.mul_le_mul_left m (show 1+L ≤ 2*L by omega)
  have s := Nat.mul_le_mul_right L (show 1+2*d+m*2 ≤ 10*h+2 by omega)
  rw [Nat.add_mul,Nat.mul_assoc m 2 L] at s
  omega

private theorem nextCharge {S : Mono} {i : Nat} (large : 1000*d ≤ h) (nd : n ≤ d)
    (prev : S.nodes.length ≤ (10*h+2)^i) :
    (bump n a S).nodes.length ≤ (10*h+2)^(i+1) := by
  rw [pow_succ']
  exact (bumpSize n a S).trans (Nat.mul_le_mul (by omega) prev)

private theorem overhead {x y z : Nat} (hd : 7 ≤ d) (large : 1000*d ≤ h) (uh : u ≤ h)
    (hx : x ≤ charge h u) (hy : y ≤ charge h u) (hz : z ≤ charge h u) :
    1+d*z+d+d+(d+2)^2*(x+y+1)*10 ≤ rate h := by
  let Q := charge h u
  have p : 1 ≤ Q := Nat.pow_pos (by omega : 0 < 10*h+2)
  have r : d ≤ (d+2)^2 := by rw [pow_two]; exact
    (show d ≤ d+2 by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  have c := Nat.mul_le_mul r hz
  have s := Nat.mul_le_mul_left ((d+2)^2) (show x+y+1 ≤ 3*Q by omega)
  have e : d ≤ (d+2)^2*Q := r.trans (Nat.le_mul_of_pos_right _ p)
  have bound : 1+d*z+d+d+(d+2)^2*(x+y+1)*10 ≤ (d+2)^2*Q*34 := by
    rw [show (d+2)^2*(3*Q) = 3*((d+2)^2*Q) by ring] at s
    change d*z ≤ (d+2)^2*Q at c
    omega
  apply bound.trans
  have b : (d+2)^2 ≤ (10*h+2)^2 := Nat.pow_le_pow_left (by omega) _
  have l : 34 ≤ 10*h+2 := by omega
  apply (Nat.mul_le_mul (Nat.mul_le_mul_right Q b) l).trans
  unfold Q charge rate BinaryFunding.q
  rw [←pow_add,←pow_succ]
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem stateCharge (hd : 7 ≤ d) (large : 1000*d ≤ h) (pos : 1 ≤ u) (uh : u ≤ h)
    (md : m ≤ d) (nd : n ≤ d) (fit : ∀ i, (Ts i).nodes.length ≤ charge h (u-1)) :
    let A := baseJoin d Ts
    let B := bump n a A
    let C := bump n a B
    (bump n a C).nodes.length ≤ charge h u ∧
    1+d*C.nodes.length+d+d+(d+2)^2*(A.nodes.length+B.nodes.length+1)*10 ≤ rate h := by
  intro A B C
  have small : 1 ≤ charge h (u-1) := Nat.pow_pos (by omega : 0 < 10*h+2)
  have ca : A.nodes.length ≤ (10*h+2)^(6*(u-1)+1) := by
    rw [pow_succ']
    exact joinCharge large md small fit
  have cb := nextCharge (a:=a) large nd ca
  have cc := nextCharge (a:=a) large nd cb
  have ce := nextCharge (a:=a) large nd cc
  refine ⟨ce.trans (Nat.pow_le_pow_right (by omega) (by omega)),?_⟩
  exact overhead hd large uh
    (ca.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    (cb.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    (cc.trans (Nat.pow_le_pow_right (by omega) (by omega)))

#print axioms chargeBase
#print axioms stateCharge
end TreeThree.FanCut
