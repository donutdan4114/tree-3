import TreeThree.CapWindow

/-! Evaluate the number of endgame inversions bought by the
successive nonbinary insertions, without evaluating the large games. -/
namespace TreeThree.CapHeight
open CombReplay (tower)
open Layers (endpoint step top run)
open Bound (ack ack_four ack_succ_zero)
open MultiOrder (W)

theorem ready : 13 ≤ W 0 := by
  have := MultiOrder.large 0
  have := DecimalReduction.magnitude
  omega

theorem small : tower 3 = 65536 := by decide +kernel

theorem six : Cascade.close 6 = 262144 := by
  rw [←ExtraCap.scoreClose (by decide),Bracket.score,
    show endpoint 6 = 6 from rfl,show 6-3=3 from rfl,small]

private theorem orderFour : ack 4 1 + 3 = 65536 := (ack_four 1).trans small

private theorem first (m : Nat) : step m (2*m+2) = ack (m+1) 1 + (2*m+1) := by
  rw [step,if_neg (by omega),if_neg (by omega),Nat.sub_self,ack_succ_zero (m+1)]

private theorem entry (m k x t y : Nat) (eq : m+1 = k) (turn : t = 2*m+2)
    (sum : y+3 = x+(2*m+1)) (h : ack k 1 + 3 = x) :
    step m t = y := by
  rw [turn,first,eq]
  omega

private theorem arm : step 3 8 = 65540 := entry 3 4 65536 8 65540 rfl rfl rfl orderFour

private theorem layer : endpoint 8 = step 3 8 := by
  rw [endpoint,show top 8 - 2 = 0+1 from rfl,run,run]

theorem height : endpoint 8 = 65540 := layer.trans arm

def rounds : Nat := tower 65537

theorem eight : Cascade.close 8 = 4 * rounds := by
  have g := TowerResidues.grow 65537
  rw [←ExtraCap.scoreClose (by decide),Bracket.score,height,
    show 65540-3=65537 from rfl,rounds]
  omega

theorem plenty : 65539 ≤ rounds := TowerResidues.grow _

#print axioms six
#print axioms height
#print axioms eight
#print axioms plenty
end TreeThree.CapHeight
