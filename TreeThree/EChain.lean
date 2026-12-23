import TreeThree.EChainSize
import TreeThree.EPreludeDefs

/-! Each code has a zero. Strictly below any zero it has only a chain
of ones. Thus it is admissible in D and avoids the common first move
of the eight chain preludes. -/
namespace TreeThree.EChain
open NativeBranches FundingShapes
open Small (E hit)
open Opening OpeningHC

theorem exclude {n : Nat} (ys : Fin n → Bi) (ban : ∀ k, ¬ Enters (graft B ys) (tag k))
    (x : Obj) (b : Bool) (d : Nat) : ¬ Enters (graft B ys) (encode b d x) := by
  induction x generalizing b d with
  | zero k =>
    rw [encode]
    exact ban _
  | one xs ih =>
    rw [encode]
    intro e
    rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨i,dive⟩
    · contradiction
    rw [arms] at dive
    split at dive
    · exact ih _ false 0 dive
    exact blue_not_stem ys 0 dive

private theorem excludeUnary (X : Bi)
    (bad : ∀ k, ¬ Enters X (stem C k (leaf C)))
    (x : Obj) (b : Bool) (d : Nat) : ¬ Enters (unary B X) (encode b d x) := by
  apply exclude
  intro k e
  cases k with
  | zero =>
    obtain ⟨j,_⟩ := forcedDive _ _ _ _ (by decide : 0 < 1) e
    exact j.elim0
  | succ k =>
    rcases (constructorLaw ..).mp e with ⟨_,_,_,f⟩|⟨_,dive⟩
    · exact bad k (f 0)
    exact blue_not_stem _ k dive

private theorem fork_not_stem (k : Nat) :
    ¬ Enters (fork C (leaf C) (leaf C)) (stem C k (leaf C)) := by
  induction k with
  | zero =>
    intro e
    obtain ⟨i,_⟩ := forcedDive _ _ _ _ (by decide : 0 < 2) e
    exact i.elim0
  | succ k ih =>
    intro e
    obtain ⟨_,dive⟩ := forcedDive _ _ _ _ (by decide : 1 < 2) e
    exact ih dive

theorem excludeFan (x : Obj) (b : Bool) (d : Nat) :
    ¬ Enters (fork B (leaf C) (leaf C)) (encode b d x) := by
  apply exclude
  intro k e
  cases k with
  | zero =>
    obtain ⟨i,_⟩ := forcedDive _ _ _ _ (by decide : 0 < 2) e
    exact i.elim0
  | succ k =>
    obtain ⟨_,dive⟩ := forcedDive _ _ _ _ (by decide : 1 < 2) e
    exact blue_not_stem _ k dive

private theorem pull {T Q : Small.Bi} {X : Bi} {b : Bool} {d : Nat}
    (test : E (real X) Q)
    (no : ¬ Enters X (encode b d (view (BinaryNative.top T)))) :
    ¬ E Q (code b d T) := by
  obtain ⟨f⟩ := test
  rintro ⟨g⟩
  exact no ((NativeBranches.exact ..).mpr ⟨g.comp f⟩)

theorem accepts {T : Small.Bi} (ht : after hit E₀ T) (b : Bool) {d : Nat} (_hd : d ≤ 2) :
    after hit D (code b d T) := by
  refine ⟨marked ht b d,?_,?_⟩
  · refine pull ?_ (excludeUnary (leaf B) (blue_not_stem Fin.elim0) _ _ _)
    rw [←Patterns.realize_eq]
    exact Alphabet.fits_iff.mp (by decide +kernel)
  · refine pull ?_ (excludeFan _ _ _)
    rw [←Patterns.realize_eq]
    exact Alphabet.fits_iff.mp (by decide +kernel)

theorem avoid {T : Small.Bi} (_ht : after hit E₀ T) (b : Bool) {d : Nat} (_hd : d ≤ 2) :
    ¬ E EPrelude.blocker (code b d T) := by
  refine pull ?_ (excludeUnary (fork C (leaf C) (leaf C)) fork_not_stem _ _ _)
  rw [←Patterns.realize_eq]
  exact Alphabet.fits_iff.mp (by decide +kernel)

#print axioms reflection
#print axioms pattern
#print axioms accepts
#print axioms avoid
#print axioms mixedSize
#print axioms strict
end TreeThree.EChain
