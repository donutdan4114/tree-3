import TreeThree.ELOneSafe
import TreeThree.ELOneSize

/-! The L₁ continuation after E₀ can be replayed 61 times per term
after 361 preliminary moves in D. -/
namespace TreeThree.ELOne
open NativeBranches FundingShapes
open EFunded (Eligible)
open Small (E hit)
open Opening (after score)
open OpeningFour (residual)
open OpeningHC (D)

theorem fee (T : Small.Bi) (h : Eligible P T) (d : Nat) (hd : d < 61) :
    (code d T).n ≤ 61*T.n+60 := by
  have a := planSize (plan T) d
  rw [selected h,EChain.rawSize h.1] at a
  change ((plan T).code d).nodes.length ≤ _
  omega

theorem grow (T : Small.Bi) (_h : Eligible P T) (d e : Nat) (lt : d < e) (_he : e < 61) :
    (code d T).n < (code e T).n := planGrow (plan T) lt

theorem reflection (S : Small.Bi) (hs : Eligible P S) (T : Small.Bi) (ht : Eligible P T)
    (d : Nat) (_hd : d < 61) (e : Nat) (he : e < 61) (cmp : E (code d S) (code e T)) :
    E S T := by
  have h := planReflect (s:=plan S) (t:=plan T) (d:=d) he ((NativeBranches.exact ..).mpr cmp)
  rw [selected hs,selected ht] at h
  obtain ⟨a⟩ := (EChain.original hs.1).1
  obtain ⟨b⟩ := (NativeBranches.exact ..).mp h
  obtain ⟨c⟩ := (EChain.original ht.1).2
  exact ⟨c.comp (b.comp a)⟩

theorem good (T : Small.Bi) (_h : Eligible P T) (d : Nat) (_hd : d < 61) :
    after hit D (code d T) ∧ ¬ E (Small.path 1 0 1) (code d T) :=
  planAfter (plan T) d

theorem transfer : 361 + 61 * residual P ≤ score hit D :=
  EFunded.transfer (P:=P) (c:=61) (extra:=60) code (by decide) (by decide)
    fee grow reflection good

theorem discard : 1 + residual P ≤ score hit D := by
  have := transfer
  omega

#print axioms reflection
#print axioms transfer
#print axioms discard
end TreeThree.ELOne
