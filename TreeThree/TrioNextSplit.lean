import TreeThree.TrioNextBounds

/-! Once the wide shapes are affordable, their entire contribution
is a cardinality. Only the narrow subsequence needs optimization. -/
namespace TreeThree.TrioNext
open TreeResearch GlobalExchange
open QuadPhase (Trio Match cost Play)
open TrioMore (Pair Three pair triple)
open Profile (Present)
open ProfileTrees (E)
variable {x y z : Trio} {xs pre tail ys : List Trio} {t b k n j r : Nat} {P : Trio → Prop}


def Large (k : Nat) (P : Trio → Prop) (pre : List Trio) (x : Trio) :=
  Live P pre x ∧ Wide (k+2) x

def Small (k : Nat) (P : Trio → Prop) (pre : List Trio) (x : Trio) :=
  Live P pre x ∧ ¬ Wide (k+2) x

open scoped Classical

noncomputable def wideTerms (k : Nat) (tail : List Trio) :=
  tail.filter (fun x => !decide (¬ Wide (k+2) x))

noncomputable def narrowTerms (k : Nat) (tail : List Trio) :=
  tail.filter (fun x => decide (¬ Wide (k+2) x))

theorem wideMem : x ∈ wideTerms k tail ↔ x ∈ tail ∧ Wide (k+2) x := by
  simp [wideTerms]

theorem narrowMem : x ∈ narrowTerms k tail ↔ x ∈ tail ∧ ¬ Wide (k+2) x := by
  simp [narrowTerms]

theorem Paid.lists (paid : Paid k t P pre) (opt : Opt t P (pre++tail)) :
    Lists (Large k P pre) [] (wideTerms k tail) := by
  have h := opt.suffix
  refine ⟨?_,?_,?_⟩
  · intro x m
    obtain ⟨u,w⟩ := wideMem.mp m
    exact ⟨⟨h.2.1 x u,w⟩,by simp⟩
  · rw [List.Nodup,List.pairwise_map]
    have uniq : Profile.Unique Match (wideTerms k tail) :=
      (Profile.necessary h.1).1.sublist (List.filter_sublist ..)
    exact uniq.imp (fun z e => z (shapeEq.mp e))
  rintro x ⟨⟨a,w⟩,_⟩
  obtain ⟨y,m,e,f⟩ := h.maxed.initial law a (paid x a w).le
  exact List.mem_map.mpr ⟨y,wideMem.mpr ⟨m,w.up e⟩,shapeEq.mpr ⟨f,e⟩⟩

/-- Sort an arbitrary optimum at an affordable cut, leaving the
relative order of each of its two subsequences unchanged. -/
theorem Paid.sort (paid : Paid k t P pre) (opt : Opt t P (pre++tail)) :
    Opt (t + pre.length) (Live P pre) (wideTerms k tail ++ narrowTerms k tail) ∧
    (wideTerms k tail).length + (narrowTerms k tail).length = tail.length := by
  have h := opt.suffix
  obtain ⟨ok,len⟩ : Play (t+pre.length) (wideTerms k tail ++ narrowTerms k tail) ∧
      (wideTerms k tail ++ narrowTerms k tail).length = tail.length :=
    DecimalExchange.moveOutsidersFirst (fun x => decide (¬ Wide (k+2) x))
      (fun _ _ e m => decide_eq_true (fun a => of_decide_eq_true m (a.up e))) h.1
      (fun x m f => (paid x (h.2.1 x m) (by simpa using f)).le)
  refine ⟨⟨ok,?_,by rw [len]; exact h.2.2⟩,by rwa [List.length_append] at len⟩
  intro x m
  rcases List.mem_append.mp m with m|m
  · exact h.2.1 _ (wideMem.mp m).1
  exact h.2.1 _ (narrowMem.mp m).1

/-- The smaller game remembers only the original prefix.
No exclusion from the compulsory wide terms needs to be retained. -/
theorem Paid.narrow (paid : Paid k t P pre) (opt : Opt t P (pre++tail)) :
    Opt (t + pre.length + (wideTerms k tail).length) (Small k P pre) (narrowTerms k tail) := by
  have h := (paid.sort opt).1.suffix
  refine ⟨h.1,fun x m => ⟨(h.2.1 x m).1,(narrowMem.mp m).2⟩,?_⟩
  intro ys leg all
  exact h.2.2 ys leg (fun y m => ⟨(all _ m).1,fun z p e =>
    (all _ m).2 ((wideMem.mp p).2.up e)⟩)

/-- Every wide shape contributes one move. The remaining length
is exactly the length of the best restricted play at the raised allowance. -/
theorem Paid.reduction (paid : Paid k t P pre) (opt : Opt t P (pre++tail)) :
    ∃ S : Finset (Set Trio),
      (∀ r, r ∈ S ↔ ∃ x, Large k P pre x ∧ shape x = r) ∧
      S.card + (narrowTerms k tail).length = tail.length ∧
      Opt (t+pre.length+S.card) (Small k P pre) (narrowTerms k tail) := by
  obtain ⟨S,n,a⟩ := (paid.lists opt).card
  refine ⟨S,?_,by rw [n]; exact (paid.sort opt).2,by rw [n]; exact paid.narrow opt⟩
  intro r
  simpa [Live] using a r

#print axioms Paid.lists
#print axioms Paid.sort
#print axioms Paid.narrow
#print axioms Paid.reduction
end TreeThree.TrioNext
