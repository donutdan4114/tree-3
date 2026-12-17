import TreeThree.BinPay

/-! Binary exchange for the full one-colour game and for the noncomb game. -/
namespace TreeThree.BinarySplit
open TreeResearch GlobalExchange
open BinaryFunding (binary)
open CombLevels (Full)
open OuterAbsorption (Noncomb)

set_option exponentiation.threshold 1200

theorem binaryOfFull {T : Tree 1} (h : Full T) : binary T :=
  (BinaryNative.binaryIff _).mpr (OuterReserveObstruction.fullClean h).1

theorem affordable (s : Nat) (large : 2^999 ≤ s) :
    Affordable s (fun _ : Tree 1 => True) binary := by
  intro pre cut rest play perm optimal first bin
  by_cases comb : Full cut
  · intro X hx nb
    exact GlobalComb.affordable s large pre cut rest play perm optimal
      (fun T ht co => first T ht (binaryOfFull co)) comb X hx (fun co => nb (binaryOfFull co))
  · exact BinPay.affordableAt large play optimal first bin comb
      (BinBound.bound play optimal first bin large)

/-- An optimal noncomb history can be extended to an unrestricted optimum
by appending an optimal comb history. Its first binary cut is unchanged. -/
theorem affordableNoncomb (s : Nat) (large : 2^999 ≤ s) :
    Affordable s Noncomb binary := by
  intro pre cut rest play perm optimal first bin X hx nb
  obtain ⟨ys,leg,allowed,len⟩ := (peakSpec (s+peak s Noncomb) Full).1
  have fit : TreeLegal (s+(pre++cut::rest).length) ys := by rw [optimal]; exact leg
  have game := DecimalExchange.join play fit
    (fun U hu V hv e => perm U hu (OuterReserveIdeal.downward U V e (allowed V hv)))
  have exactLen : ((pre++cut::rest)++ys).length=peak s (fun _ : Tree 1 => True) := by
    rw [List.length_append,optimal,len,GlobalComb.exchange s large]
  rw [List.append_assoc,List.cons_append] at game exactLen
  exact affordable s large pre cut (rest++ys) game (fun _ _ => trivial)
    exactLen first bin X (List.mem_append_left _ hx) nb

def high (T : Tree 1) := ¬binary T
def low (T : Tree 1) := binary T ∧ ¬Full T

theorem unrestricted (s : Nat) (large : 2^999 ≤ s) :
    peak s (fun _ : Tree 1 => True) =
      peak s high + peak (s+peak s high) binary := by
  have e := factor _ _ (fun _ _ => BinaryFunding.closed) (affordable s large)
  have a : Outside (fun _ : Tree 1 => True) binary = high := by
    funext X
    exact propext ⟨fun h => h.2,fun h => ⟨trivial,h⟩⟩
  have b : Inside (fun _ : Tree 1 => True) binary = binary := by
    funext X
    exact propext ⟨fun h => h.2,fun h => ⟨trivial,h⟩⟩
  rw [a,b] at e
  exact e

theorem exchange (s : Nat) (large : 2^999 ≤ s) :
    peak s Noncomb = peak s high + peak (s+peak s high) low := by
  have e := factor _ _ (fun _ _ => BinaryFunding.closed) (affordableNoncomb s large)
  have a : Outside Noncomb binary = high := by
    funext X
    exact propext ⟨fun h => h.2,fun h => ⟨fun co => h (binaryOfFull co),h⟩⟩
  have b : Inside Noncomb binary = low := by
    funext X
    exact propext ⟨fun h => ⟨h.2,h.1⟩,fun h => ⟨h.2,h.1⟩⟩
  rw [a,b] at e
  exact e

noncomputable def v (r : Nat) := MultiOrder.W r + peak (MultiOrder.W r) high

theorem endpoint (r : Nat) : TREEn.u r = v r + peak (v r) low := by
  have large : 2^999 ≤ MultiOrder.W r :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 999≤1000))
      (Nat.le_trans OuterHistory.funded (MultiOrder.funded r))
  rw [TREEn.u,exchange _ large,←Nat.add_assoc]
  rfl

#print axioms unrestricted
#print axioms exchange
#print axioms endpoint
end TreeThree.BinarySplit
