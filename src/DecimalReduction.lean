import Funding
import FinalExchange

namespace DecimalReduction
open GlobalExchange TerminalAssembly

theorem magnitude : 4096≤CombReplay.tower 250 := by
  have lower := TowerResidues.grow 249
  have exp : 12≤CombReplay.tower 249 := by omega
  have step (n : Nat) (h : 12≤CombReplay.tower n) : 4096≤CombReplay.tower (n+1) := by
    change 2^12≤2^(CombReplay.tower n)
    exact Nat.pow_le_pow_right (by decide : 0<2) h
  rw [show 250=249+1 by decide]
  exact step 249 exp

theorem identity {w : Nat} (sharp : ControlledTriple.AntichainBound)
    (front : StandardTree.TREE 3+1=w+peak w AtMostTwo) : Publication.Identity w := by
  have bound := Funding.start front
  exact identityFromReductions sharp bound front (VerifiedFinalExchange.finalExchange w (Nat.le_trans magnitude bound))

theorem decimal {w : Nat} (sharp : ControlledTriple.AntichainBound)
    (front : StandardTree.TREE 3+1=w+peak w AtMostTwo) : StandardTree.TREE 3%10=3 :=
  (Publication.fromIdentity (identity sharp front)).1

#print axioms identity
#print axioms decimal
end DecimalReduction
