import TreeThree.StarTypesReplay
import TreeThree.StarChoice
import TreeThree.StarHigh

/-! The compulsory first triple at the actual uncapped start. In Lean
bush n counts leaves, so the two larger stars each have 2^48 vertices.
Every omitted shape at the next cost is an extension of this triple. -/
noncomputable section
namespace TreeThree.StarOpening
open TreeResearch
open QuadPhase (Trio Match cost Play)
open TrioMore (Three triple)
open TrioNext (Opt)
open StarChoice (candidate Omitted)
variable {x y : Trio} {xs : List Trio}

/-- All three exchanges together leave only one opening shape. -/
theorem first (opt : Opt Trio.initial Three (x::xs)) : MixOrder.Both x candidate :=
  StarChoice.choose opt (StarHigh.first opt) fun _ _ h g => StarTypes.actual h g opt

theorem next (opt : Opt Trio.initial Three (x::xs)) (p : Three y)
    (n : cost y = Trio.initial+1) :
    Match candidate y ↔ ¬ Profile.Present Match (x::xs) y :=
  StarChoice.layer opt (first opt) p n

theorem six (opt : Opt Trio.initial Three (x::xs)) :
    ∃ F, TagTail.Catalog (Omitted (x::xs)) F ∧ F.card = 6 :=
  StarChoice.six opt (first opt)

/-- Every maximizing play at the compulsory input is nonempty,
starts with the three specified stars, and omits exactly six shapes
of total arm size 844424930131968. -/
theorem actual (play : Play 844424930131967 xs) (ok : ∀ z ∈ xs, Three z)
    (len : xs.length = triple 844424930131967) :
    (∃ x tail, xs = x::tail ∧
      Match x (OpeningSix.stars 281474976710655 281474976710654) ∧
      Match (OpeningSix.stars 281474976710655 281474976710654) x) ∧
    (∀ y, Three y → cost y = 844424930131968 →
      (Match candidate y ↔ ¬ Profile.Present Match xs y)) ∧
    ∃ F, TagTail.Catalog (Omitted xs) F ∧ F.card = 6 := by
  have opt : Opt Trio.initial Three xs :=
    TrioNext.ofMaximum (TrioMore.tripleSpec _) play ok len
  cases xs with
  | nil =>
    have h := BinaryDelay.length (by decide) opt
    rw [List.length_nil] at h
    omega
  | cons x xs =>
    exact ⟨⟨x,xs,rfl,first opt⟩,fun _ => next opt,six opt⟩

#print axioms first
#print axioms next
#print axioms six
#print axioms actual
end TreeThree.StarOpening
end
