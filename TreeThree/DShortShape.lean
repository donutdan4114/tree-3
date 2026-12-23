import TreeThree.DModel
import TreeThree.ELOneSize

/-! A small code for the 1011 exclusion. One extra arm is enough.
The marked, green-rooted input cannot fit inside any marker by itself.
The input with a blue root is distinguished by a longer marker. -/
namespace TreeThree.DShort
open NativeBranches FundingShapes EJ DModel
open EChain (tag amt)
open EJPrelude (twoCases)
open DGoal (Eligible short)
open Small (E)
open OpeningAD (first second)

def data : Obj → Bi
  | .bare => leaf B
  | .blue t _ => t
  | .one xs => raw (.one xs)

def rank : Obj → Nat
  | .one _ => 1
  | _ => 2

def body (x : Obj) := fork C (data x) (tag (rank x))
def up := unary C (tag 2)

def Good (x : Obj) :=
  Has (raw x) ∧ ¬ Enters second (raw x) ∧ ¬ Enters up (raw x)

theorem good {T : Small.Bi} (h : Eligible short T) : Good (view T) := by
  obtain ⟨_,⟨g⟩⟩ := original h.1
  have pull {X : Bi} {p : Small.Bi} (base : E p (real X)) (no : ¬ E p T) :
      ¬ Enters X (raw (view T)) := by
    intro e
    obtain ⟨f⟩ := base
    obtain ⟨k⟩ := (NativeBranches.exact ..).mp e
    exact no ⟨g.comp (k.comp f)⟩
  refine ⟨mark h.1,pull ?_ h.1.2.2,pull ?_ h.2⟩ <;>
    rw [←Patterns.realize_eq] <;> exact Alphabet.fits_iff.mp (by decide +kernel)

theorem noLong {x : Obj} (h : Good x) : ¬ Enters (tag 2) (data x) := by
  cases x with
  | bare =>
    intro e
    have le := EChain.mono e
    change (tag 2).nodes.length ≤ 1 at le
    rw [EChain.tagSize] at le
    omega
  | blue T clear => exact fun e => clear (into (hasRoot _) e)
  | @one n xs =>
    intro e
    rw [data,raw] at e
    rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨i,dive⟩
    · contradiction
    exact h.2.2 ((constructorLaw ..).mpr (.inl
      ⟨rfl,fun _ => i,fun _ _ _ => Subsingleton.elim (α:=Fin 1) _ _,fun _ => dive⟩))

theorem bounded {x : Obj} (h : Good x) : Limited (data x) := by
  cases x with
  | bare => exact limitedTag (k:=0) (by decide)
  | blue T clear => exact limitedGreen clear
  | one xs =>
    have a : Enters (tag 2) EJPrelude.blocker := by
      apply (NativeBranches.exact ..).mpr
      rw [←Patterns.realize_eq,←Patterns.realize_eq]
      exact Alphabet.fits_iff.mp (by decide +kernel)
    have b : Enters (tag 2) (tag 3) := by
      apply (NativeBranches.exact ..).mpr
      rw [←Patterns.realize_eq,←Patterns.realize_eq]
      exact Alphabet.fits_iff.mp (by decide +kernel)
    exact ⟨clean _,h.2.1,fun e => noLong h (into a e),fun e => noLong h (into b e)⟩

theorem rankBounds (x : Obj) : 0 < rank x ∧ rank x ≤ 2 := by cases x <;> simp [rank]

theorem bodyGood {x : Obj} (h : Good x) : Has (body x) ∧ Limited (body x) := by
  have a : Has (tag (rank x)) := by
    cases x <;> exact hasRoot _
  constructor
  · exact hasNode.mpr ⟨1,a⟩
  · apply limitedNode
    intro i
    rcases twoCases i with rfl|rfl
    · exact bounded h
    exact limitedTag (rankBounds x).2

theorem dataSize (x : Obj) : amt (data x) ≤ amt (raw x) := by
  cases x with
  | bare => exact Nat.le_refl _
  | one => exact Nat.le_refl _
  | blue T clear =>
    rw [amt,amt,raw,data,unary,GoucherSize.sizeGraft]
    simp [List.finRange,List.ofFn_succ]

theorem fee (x : Obj) : amt (body x) ≤ amt (raw x) + 4 := by
  have a : amt (body x) = 1 + (amt (data x) + (rank x+1)) := by
    rw [body,fork,amt,GoucherSize.sizeGraft]
    simp [List.finRange,List.ofFn_succ,amt,EChain.tagSize]
  have := dataSize x
  have := (rankBounds x).2
  omega

end TreeThree.DShort
