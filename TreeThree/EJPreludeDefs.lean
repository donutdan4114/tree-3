import TreeThree.EPreludeDefs

/-! Excluded patterns for the two J rows in ResearchChains. -/
namespace TreeThree.EJPrelude
open NativeBranches FundingShapes

def blocker := unary B (fork C (leaf C) (leaf C))
def four := graft C (fun _ : Fin 4 => leaf B)
def three := graft C (fun i : Fin 4 => if i.val < 3 then leaf B else leaf C)
def triple := graft C (fun _ : Fin 3 => unary B (leaf C))

def Safe (T : Bi) : Prop :=
  ¬ Enters blocker T ∧ ¬ Enters four T ∧ ¬ Enters three T ∧ ¬ Enters triple T

private theorem ignoreStem {c : Fin 2} {n : Nat} {kids : Fin n → Bi}
    (h : c = B ∨ 1 < n) {S : Bi} (a : ¬ Enters (graft c kids) S) (d : Nat) :
    ¬ Enters (graft c kids) (stem C d S) := by
  induction d with
  | zero => exact a
  | succ d ih =>
    intro e
    rw [FundingShapes.stem] at e
    rcases (constructorLaw ..).mp e with ⟨eq,f,inj,_⟩|⟨_,p⟩
    · rcases h with rfl|lt
      · contradiction
      exact (Nat.not_le_of_lt lt) (NativeChildren.finiteInjection f inj)
    exact ih p

theorem safeStem (S : Bi) (ok : Safe S) (d : Nat) : Safe (stem C d S) :=
  ⟨ignoreStem (.inl rfl) ok.1 d,ignoreStem (.inr (by decide)) ok.2.1 d,
    ignoreStem (.inr (by decide)) ok.2.2.1 d,ignoreStem (.inr (by decide)) ok.2.2.2 d⟩

open Small (E hit)
open Opening (after)
open OpeningHC (D)
open OpeningAD (first second)

private theorem bridge {T : Bi} {P : Small.Bi}
    (h₁ : E (real T) P) (h₂ : E P (real T)) (S : Bi) :
    E P (real S) ↔ Enters T S := by
  unfold Enters
  rw [NativeBranches.exact]
  obtain ⟨a⟩ := h₁
  obtain ⟨b⟩ := h₂
  exact ⟨fun ⟨f⟩ => ⟨f.comp a⟩,fun ⟨f⟩ => ⟨f.comp b⟩⟩

theorem after_iff (S : Bi) : after hit D (real S) ↔
    FundingTail.hasB (real S) ∧ ¬ Enters first S ∧ ¬ Enters second S := by
  have one : E D.1 (real S) ↔ Enters first S :=
    bridge (by rw [←Patterns.realize_eq]; exact Alphabet.fits_iff.mp (by decide +kernel))
      (by rw [←Patterns.realize_eq]; exact Alphabet.fits_iff.mp (by decide +kernel)) _
  have two : E D.2 (real S) ↔ Enters second S :=
    bridge (by rw [←Patterns.realize_eq]; exact Alphabet.fits_iff.mp (by decide +kernel))
      (by rw [←Patterns.realize_eq]; exact Alphabet.fits_iff.mp (by decide +kernel)) _
  rw [after,one,two]
  refine and_congr_left' ?_
  constructor
  · intro h
    by_contra no
    exact h (fun i => (OpeningMark.bit _).resolve_left (fun c => no ⟨i,c⟩))
  · rintro ⟨i,c⟩ h
    have bad : B = 1 := c.symm.trans (h i)
    contradiction

theorem afterStem (S : Bi) (ok : after hit D (real S)) (d : Nat) :
    after hit D (real (stem C d S)) := by
  obtain ⟨h,a,b⟩ := (after_iff S).mp ok
  apply (after_iff _).mpr
  refine ⟨?_,ignoreStem (.inl rfl) a d,ignoreStem (.inl rfl) b d⟩
  induction d with
  | zero => exact h
  | succ d ih => exact GoucherSize.viaChild C (fun _ : Fin 1 => stem C d S) 0 ih

end TreeThree.EJPrelude
