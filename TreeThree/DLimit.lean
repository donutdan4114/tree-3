import TreeThree.DGoal

/-! The native language for the common suffix. A zero may be a
leaf or carry a chain of one or two green vertices. -/
namespace TreeThree.DModel
open NativeBranches FundingShapes EJ
open OpeningAD (first second)
open EChain (tag)
open EJPrelude (blocker)
open Small (E hit)
open Opening (after)
open OpeningHC (D)

def Limited (x : Bi) :=
  ¬ Enters first x ∧ ¬ Enters second x ∧ ¬ Enters blocker x ∧ ¬ Enters (tag 3) x

theorem limitedNode {n : Nat} {xs : Fin n → Bi} (h : ∀ i, Limited (xs i)) :
    Limited (graft C xs) := by
  have block {m} {ys : Fin m → Bi} (no : ∀ i, ¬ Enters (graft B ys) (xs i)) :
      ¬ Enters (graft B ys) (graft C xs) := by
    intro e
    rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨i,dive⟩
    · contradiction
    exact no i dive
  exact ⟨block (fun i => (h i).1),block (fun i => (h i).2.1),
    block (fun i => (h i).2.2.1),block (fun i => (h i).2.2.2)⟩

theorem limitedStem {x : Bi} (h : Limited x) (d : Nat) : Limited (stem C d x) := by
  induction d with
  | zero => exact h
  | succ d ih => exact limitedNode (xs:=fun _ : Fin 1 => stem C d x) (fun _ => ih)

private theorem check {x y : Bi} (h : Alphabet.fits (Patterns.realize x) (Patterns.realize y) = false) :
    ¬ Enters x y := by
  rw [Patterns.realize_eq,Patterns.realize_eq] at h
  exact fun e => Bool.false_ne_true (h.symm.trans (Alphabet.fits_iff.mpr ((NativeBranches.exact ..).mp e)))

private theorem pos {x y : Bi} (h : Alphabet.fits (Patterns.realize x) (Patterns.realize y) = true) :
    Enters x y := by
  rw [Patterns.realize_eq,Patterns.realize_eq] at h
  exact (NativeBranches.exact ..).mpr (Alphabet.fits_iff.mp h)

theorem limitedTag {k : Nat} (h : k ≤ 2) : Limited (tag k) := by
  have sub : Enters (tag k) (tag 2) := by
    have e : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases e with rfl|rfl|rfl
    · exact hasRoot _
    · exact pos (by decide +kernel)
    exact EChain.self _
  have a : Limited (tag 2) := by
    unfold Limited
    exact ⟨check (by decide +kernel),check (by decide +kernel),
      check (by decide +kernel),check (by decide +kernel)⟩
  exact ⟨fun h => a.1 (into h sub),fun h => a.2.1 (into h sub),
    fun h => a.2.2.1 (into h sub),fun h => a.2.2.2 (into h sub)⟩

theorem limitedFree {x : Bi} (h : ¬ Enters first x) (no : ¬ Enters (tag 1) x) :
    Limited x := by
  refine ⟨h,?_,?_,?_⟩ <;> intro e <;> exact no (into (pos (by decide +kernel)) e)

theorem limitedGreen {x : Bi} (h : ¬ Has x) : Limited x :=
  limitedFree (fun e => h (into (hasRoot _) e)) (fun e => h (into (hasRoot _) e))

theorem safe {x : Bi} (m : Has x) (h : Limited x) : DGoal.Safe (real x) := by
  have pull {q : Small.Bi} {y : Bi} (fit : E (real y) q) (no : ¬ Enters y x) :
      ¬ E q (real x) := by
    obtain ⟨f⟩ := fit
    rintro ⟨g⟩
    exact no ((NativeBranches.exact ..).mpr ⟨g.comp f⟩)
  refine ⟨⟨(EJPrelude.after_iff x).mpr ⟨?_,h.1,h.2.1⟩,pull ?_ h.2.2.1⟩,pull ?_ h.2.2.2⟩
  · obtain ⟨f⟩ := (NativeBranches.exact ..).mp m
    exact ⟨f.f (0 : Fin 1), f.label (0 : Fin 1)⟩
  · rw [←Patterns.realize_eq]; exact Alphabet.fits_iff.mp (by decide +kernel)
  · rw [←Patterns.realize_eq]; exact Alphabet.fits_iff.mp (by decide +kernel)

end TreeThree.DModel
