import FiniteAbsorption
import FiniteTerminal
import FriedmanOrderBridge
import SmallTreeCalibration

namespace AllTreeArithmetic
open StandardTree CombReplay TowerResidues

/-- The arithmetic conjecture, using the attained maximum in the preserved
unrestricted meet-table definition. All game-theoretic hypotheses are discharged. -/
theorem identity (n : Nat) (hn : 3≤n) :
    ∃ w : Nat, tower 250≤w ∧ TREE n=4*tower (w-3)-1 := by
  obtain ⟨q,rfl⟩ : ∃ q, n=q+1 := ⟨n-1,by omega⟩
  have hq : 2≤q := by omega
  obtain ⟨c,front⟩ := FiniteAbsorption.global q hq
  have fund := FiniteFunding.funded c hq
  obtain ⟨w,hw,tail⟩ := FiniteTerminal.finish (FiniteCut.W c) (by omega)
  exact ⟨w,by omega,by omega⟩

/-- Choose one height simultaneously for each natural input. -/
noncomputable def height (n : Nat) : Nat :=
  if h : 3≤n then (identity n h).choose else 0

theorem height_spec (n : Nat) (hn : 3≤n) :
    tower 250≤height n ∧ TREE n=4*tower (height n-3)-1 := by
  simpa [height,hn] using (identity n hn).choose_spec

theorem four : ∃ w : Nat, tower 250≤w ∧ TREE 4=4*tower (w-3)-1 :=
  identity 4 (by decide)

theorem orderIdentity (n : Nat) (hn : 3≤n) :
    ∃ w : Nat, tower 250≤w ∧ FriedmanOrderBridge.TREE n=4*tower (w-3)-1 := by
  rw [FriedmanOrderBridge.TREE_eq_native]
  exact identity n hn

/-- The number is one less than a power of two with exponent at least two.
Both the number and its successor have explicit proper factors. -/
theorem mersenne (n : Nat) (hn : 3≤n) :
    ∃ e : Nat, 2≤e ∧ TREE n+1=2^e := by
  obtain ⟨w,hw,eq⟩ := identity n hn
  have g := grow 250
  have sub : w-3=(w-4)+1 := by omega
  let e := 2+tower (w-4)
  have power : 4*tower (w-3)=2^e := by
    rw [sub]; change 4*2^(tower (w-4))=2^(2+tower (w-4)); rw [Nat.pow_add]
  have pos := Nat.two_pow_pos e
  exact ⟨e,by dsimp [e]; omega,by omega⟩

theorem threeDividesTree (n : Nat) (hn : 3≤n) : 3 ∣ TREE n := by
  obtain ⟨w,hw,eq⟩ := identity n hn
  have g := grow 250
  rw [eq]; change 3 ∣ last (w-3)
  rw [show w-3=(w-5)+2 by omega]
  exact threeDivides _

theorem composite (n : Nat) (hn : 3≤n) :
    ∃ a b : Nat, 1<a ∧ 1<b ∧ a*b=TREE n := by
  obtain ⟨w,hw,eq⟩ := identity n hn
  have g := grow 250
  rw [eq]
  change ∃ a b : Nat, 1<a ∧ 1<b ∧ a*b=last (w-3)
  rw [show w-3=(w-5)+2 by omega]
  exact factors _

theorem successorComposite (n : Nat) (hn : 2≤n) :
    ∃ a b : Nat, 1<a ∧ 1<b ∧ a*b=TREE n+1 := by
  by_cases two : n=2
  · subst n; exact ⟨2,2,by decide,by decide,by rw [SmallTreeCalibration.TREE_two]⟩
  obtain ⟨e,he,eq⟩ := mersenne n (by omega)
  obtain ⟨r,rfl⟩ : ∃ r, e=r+1 := ⟨e-1,by omega⟩
  have big := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤r)
  exact ⟨2,2^r,by decide,by omega,by rw [eq,Nat.pow_succ,Nat.mul_comm]⟩

#print axioms identity
#print axioms orderIdentity
#print axioms four
#print axioms height_spec
#print axioms mersenne
#print axioms threeDividesTree
#print axioms composite
#print axioms successorComposite
end AllTreeArithmetic
