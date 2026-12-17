import JointReview
import UnrestrictedDecimal

namespace PublicationPrep
open CombReplay StandardTree

def uniqueContract : Prop := ∀ n : Nat, 3 ≤ n →
  ∃! h : Nat, tower 250 + 3 ≤ h ∧ FriedmanOrderBridge.TREE n = 4 * tower (h-3) - 1

def strictContract : Prop := ∀ n m : Nat, 3 ≤ n → n < m →
  AllTreeArithmetic.height n < AllTreeArithmetic.height m

def identityContract : Prop := tower 250 ≤ OuterAbsorption.w ∧
  TREE 3 = 4 * tower (OuterAbsorption.w - 3) - 1

-- These bindings formalize already printed consequences using the released proof terms.
theorem uniqueHeight (n : Nat) (hn : 3 ≤ n) :
    ∃! h : Nat, tower 250 + 3 ≤ h ∧ FriedmanOrderBridge.TREE n = 4 * tower (h-3) - 1 := by
  obtain ⟨w, fund, value⟩ := ReviewCodex.strong n hn
  refine ⟨w, ⟨fund, value⟩, ?_⟩
  rintro v ⟨fund', value'⟩
  have p := TowerResidues.grow (w-3)
  have p' := TowerResidues.grow (v-3)
  rcases Nat.lt_trichotomy (w-3) (v-3) with lt | eq | gt
  · have := TREEnDigits.towerStrict lt; omega
  · omega
  · have := TREEnDigits.towerStrict gt; omega

theorem heightStrict (n m : Nat) (hn : 3 ≤ n) (lt : n < m) :
    AllTreeArithmetic.height n < AllTreeArithmetic.height m := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r+3 := ⟨n-3, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, m = s+3 := ⟨m-3, by omega⟩
  rw [JointReview.heightAgreement, JointReview.heightAgreement]
  exact TREEnDigits.heightStrict (by omega)

theorem originalIdentity : tower 250 ≤ OuterAbsorption.w ∧
    TREE 3 = 4 * tower (OuterAbsorption.w - 3) - 1 := UnrestrictedDecimal.identity

-- Controls change expected specifications only. All released exports stay untouched.
def changedIndex : Prop := ∀ n : Nat, 3 ≤ n → ∃ h : Nat,
  tower 251 + 3 ≤ h ∧ FriedmanOrderBridge.TREE n = 4 * tower (h-3) - 1
def changedBoundary : Prop := ∀ n m k : Nat, 3≤n → n<m →
  (FriedmanOrderBridge.TREE n % 10^k = FriedmanOrderBridge.TREE m % 10^k ↔ k+3 ≤ AllTreeArithmetic.height n)
def changedPrimeDomain : Prop := ¬ ∃ n : Nat, 2 < n ∧ Nat.Prime (TREE n + 1)
opaque changedOpaqueBody {α : Sort u} (a : α) : α := let x := a; x
def changedHelperBody (p : (_ : Nat) ×' Nat) : Nat := p.1

#print axioms uniqueHeight
#print axioms heightStrict
#print axioms originalIdentity
end PublicationPrep
