import TreeThree.OpeningTable
import TreeThree.OpeningRename

/-! The comparison left by OpeningTwo can be made separately for the
fourteen rows, working at turn five. This is an exact decomposition.
No assumption on the length of any particular continuation is used. -/
namespace TreeThree.OpeningFour
open TreeResearch GlobalExchange Small Opening Alphabet
open OpeningHC (D E₀)
open FriedmanOrderBridge (TREE)

theorem length : menu.length = 14 := rfl

theorem valid {P : Bi} (m : P ∈ menu) : P.n = 4 ∧ after hit E₀ P := by
  have ok := List.all_eq_true.mp certified _ m
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,marked_iff,Bool.not_eq_true',
    Bool.eq_false_iff,fits_iff] at ok
  exact ⟨ok.1.1.1,ok.1.1.2,fun h => ok.1.2 (fits_iff.mpr h),fun h => ok.2 (fits_iff.mpr h)⟩

private theorem unpack {T : Bi} (ok : span T = true) (h : after hit E₀ T) :
    ∃ P ∈ menu, E T P := by
  simp only [span,(marked_iff _).mpr h.1,Bool.not_true,Bool.false_or,
    Bool.or_eq_true,fits_iff,h.2.1,h.2.2,false_or,List.any_eq_true] at ok
  exact ok

/-- A smaller move may always be enlarged to a listed tree.
This costs no suffix moves, by transitivity of embeddings. -/
theorem cover {T : Bi} (size : T.n ≤ 4) (h : after hit E₀ T) :
    ∃ P ∈ menu, E T P := by
  by_cases low : T.n ≤ 3
  · exact unpack (List.all_eq_true.mp small _ (mem_symbols.mpr low)) h
  obtain ⟨U,m,⟨a⟩,⟨b⟩⟩ := OpeningRename.listed (T:=T) (n:=3) (by omega)
  have hu : after hit E₀ U := by
    refine ⟨fun bad => h.1 (fun i => (a.label i).symm.trans (bad (a.f i))),?_,?_⟩
    · rintro ⟨k⟩
      exact h.2.1 ⟨b.comp k⟩
    · rintro ⟨k⟩
      exact h.2.2 ⟨b.comp k⟩
  obtain ⟨P,z,⟨g⟩⟩ := unpack (List.all_eq_true.mp large U m) hu
  exact ⟨P,z,⟨g.comp a⟩⟩

noncomputable def residual (P : Bi) := peak 5 (fun T => after hit E₀ T ∧ ¬ E P T)

/-- A bound for E₀ is equivalent to one inequality per row of the table. -/
theorem split (n : Nat) :
    score hit E₀ ≤ n ↔ ∀ P ∈ menu, 1 + residual P ≤ n := by
  constructor
  · intro h P m
    obtain ⟨size,legal⟩ := valid m
    obtain ⟨xs,ok,all,len⟩ := (peakSpec 5 (fun T => after hit E₀ T ∧ ¬ E P T)).1
    have play : TreeLegal 4 (P::xs) := ⟨size.le,fun _ k => (all _ k).2,ok⟩
    have cap : (P::xs).length ≤ score hit E₀ := by
      apply (peakSpec 4 (after hit E₀)).2 _ play
      intro T k
      rcases List.mem_cons.mp k with rfl|k
      · exact legal
      exact (all _ k).1
    rw [List.length_cons,len] at cap
    unfold residual
    omega
  · intro h
    unfold score
    obtain ⟨xs,ok,all,len⟩ := (peakSpec 4 (after hit E₀)).1
    rw [←len]
    cases xs with
    | nil => exact Nat.zero_le _
    | cons T ts =>
      obtain ⟨P,m,⟨a⟩⟩ := cover ok.1 (all T (.head _))
      have cap : ts.length ≤ residual P := by
        apply (peakSpec 5 (fun X => after hit E₀ X ∧ ¬ E P X)).2 _ ok.2.2
        intro X k
        refine ⟨all _ (.tail _ k),?_⟩
        rintro ⟨b⟩
        exact ok.2.1 X k ⟨b.comp a⟩
      have := h P m
      rw [List.length_cons]
      omega

theorem oneOpening (h : ∀ P ∈ menu, 1 + residual P ≤ score hit D) :
    TREE 3 = 3 + score OpeningLift.anyTree D ∧ TREEn.u 0 = 4 + score (Front.allow 0) D :=
  OpeningTwo.ifD ((split _).mpr h)

#print axioms valid
#print axioms cover
#print axioms split
#print axioms oneOpening
end TreeThree.OpeningFour
