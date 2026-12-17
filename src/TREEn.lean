import MultiGlobal
import GlobalComb
import DynamicLex
import FriedmanOrderBridge

/-! The structural identity for every TREE(n), n ≥ 3 (Claude, independent track).

The q-colour global theorem `MultiGlobal.global` replaces the two-colour step
`GlobalColour.global`; every later reduction of the TREE(3) development is a statement
about one-colour games at an arbitrary funded clock and is reused unchanged. -/
set_option exponentiation.threshold 1200
namespace TREEn
open TreeResearch StandardTree GlobalExchange OuterAbsorption MultiOrder
open CombReplay (tower)
open TowerResidues (last)

noncomputable def u (r : Nat) := W r+peak (W r) Noncomb
noncomputable def w (r : Nat) := u r+peak (u r) CombLevels.ThreeOrMore

theorem front (r : Nat) : TREE (r+3)+1=w r+peak (w r) TerminalAssembly.AtMostTwo := by
  have first := MultiGlobal.global r
  have b1000 : 2^1000≤W r := Nat.le_trans OuterHistory.funded (funded r)
  have b999 : 2^999≤W r := Nat.le_trans (Nat.pow_le_pow_right (by decide) (by decide : 999≤1000)) b1000
  rw [GlobalComb.exchange (W r) b999] at first
  have mag := DecimalReduction.magnitude
  have fund := MultiOrder.large r
  have bigU : 4096≤u r := by unfold u; omega
  have next := VerifiedCombExchange.finalC2 (u r) bigU
  change peak (u r) CombLevels.Full=peak (u r) CombLevels.ThreeOrMore+peak (w r) TerminalAssembly.AtMostTwo at next
  change TREE (r+3)+1=W r+(peak (W r) Noncomb+peak (u r) CombLevels.Full) at first
  rw [next] at first
  unfold w u at *; omega

theorem funded (r : Nat) : tower 250+3≤w r := by
  have := MultiOrder.large r
  unfold w u; omega

/-- TREE(r+3) = 4·tower(w−3) − 1 with w ≥ tower 250 + 3. -/
theorem identity (r : Nat) : tower 250+3≤w r ∧ TREE (r+3)=last (w r-3) := by
  have fund := funded r
  have mag := DecimalReduction.magnitude
  have eq := TerminalAssembly.terminal DynamicLex.antichainBound (by omega : 5≤w r)
    (VerifiedFinalExchange.finalExchange (w r) (by omega))
  have fr := front r
  have pos := TowerResidues.grow (w r-3)
  refine ⟨fund,?_⟩
  unfold last; omega

/-- **Main theorem.** For every n ≥ 3 there is a w ≥ tower 250 + 3 with TREE(n) = 4·b_{w−3} − 1. -/
theorem main (n : Nat) (h : 3≤n) : ∃ w, tower 250+3≤w ∧ TREE n=4*tower (w-3)-1 := by
  obtain ⟨r,rfl⟩ : ∃ r, n=r+3 := ⟨n-3,by omega⟩
  exact ⟨w r,identity r⟩

/-- The same statement for Friedman's TREE[n]: longest bad sequence of finite rooted
posets with n labels, the i-th of at most i vertices, under injective label- and
infimum-preserving embeddings. -/
theorem friedman (n : Nat) (h : 3≤n) :
    ∃ w, tower 250+3≤w ∧ FriedmanOrderBridge.TREE n=4*tower (w-3)-1 := by
  rw [FriedmanOrderBridge.TREE_eq_native]; exact main n h

/-! ### Consequences, uniform in n -/
theorem lastDigit (n : Nat) (h : 3≤n) : TREE n%10=3 := by
  obtain ⟨w,fund,e⟩ := main n h
  have := TowerResidues.grow 250
  rw [e,show w-3=(w-5)+2 by omega]
  exact CombReplay.lastDigit _

theorem threeDivides (n : Nat) (h : 3≤n) : 3∣TREE n := by
  obtain ⟨w,fund,e⟩ := main n h
  have := TowerResidues.grow 250
  rw [e,show w-3=(w-5)+2 by omega]
  exact TowerResidues.threeDivides _

theorem composite (n : Nat) (h : 3≤n) :
    ∃ a b, TREE n=a*b ∧ 1<a ∧ 1<b := by
  obtain ⟨w,fund,e⟩ := main n h
  have := TowerResidues.grow 250
  obtain ⟨f,g1,g2⟩ := Publication.symbolic (w-5)
  refine ⟨_,_,?_,g1,g2⟩
  rw [e]; rw [show w-3=w-5+2 by omega]; exact f

theorem twentyDigits (n : Nat) (h : 3≤n) : TREE n%10^20=94460301413731794943 := by
  obtain ⟨w,fund,e⟩ := main n h
  have := TowerResidues.grow 250
  rw [e]; exact DecimalSuffix.twenty _ (by omega)

/-- Every modulus m with m + 3 ≤ w is determined by the tower alone. -/
theorem modulus (r : Nat) {m : Nat} (pos : 0<m) (bound : m+3≤w r) : TREE (r+3)%m=last m%m := by
  rw [(identity r).2]
  exact TowerResidues.stableLast m pos _ _ (by omega) (by omega)

/-- All n ≥ 3 share every modulus up to tower 250: in particular TREE(n) ≡ TREE(3). -/
theorem sameResidues (r s : Nat) {m : Nat} (pos : 0<m) (bound : m≤tower 250) :
    TREE (r+3)%m=TREE (s+3)%m := by
  rw [modulus r pos (by have := funded r; omega),modulus s pos (by have := funded s; omega)]

#print axioms front
#print axioms identity
#print axioms main
#print axioms friedman
#print axioms lastDigit
#print axioms threeDivides
#print axioms composite
#print axioms twentyDigits
#print axioms sameResidues
end TREEn
