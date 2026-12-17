import Mathlib.Combinatorics.SetFamily.KruskalKatona

/-! Squarefree lower shadows used in the four-variable homogeneous upper bound.
A family is shifted towards smaller ground vertices. For such a family,
deleting its initial consecutive vertices enumerates the shadow exactly once. -/
namespace FourShadow
open Finset
attribute [-instance] instDecidableEqFin
open scoped FinsetFamily

abbrev Family (n : ℕ) := Finset (Finset (Fin n))

def Shifted (F : Family n) : Prop :=
  ∀ s∈F, ∀ j∈s, ∀ i : Fin n, i<j → i∉s → insert i (s.erase j) ∈ F

noncomputable def initials (s : Finset (Fin n)) : Finset (Fin n) := by
  classical exact s.filter (fun i => ∀ j : Fin n, j<i → j∈s)

theorem mem_initials {s : Finset (Fin n)} {i : Fin n} :
    i∈initials s ↔ i∈s ∧ ∀ j : Fin n, j<i → j∈s := by
  classical exact mem_filter

/-- Delete an initial vertex. The erased facet determines both the source set
and the deleted vertex (the least element missing from that facet). -/
theorem erase_initial_injective {s t : Finset (Fin n)} {i j : Fin n}
    (hi : i∈initials s) (hj : j∈initials t) (e : s.erase i=t.erase j) :
    i=j ∧ s=t := by
  classical
  obtain ⟨is,all⟩ := mem_initials.mp hi
  obtain ⟨jt,all'⟩ := mem_initials.mp hj
  have notLt : ¬i<j := by
    intro lt
    have h : i∈t.erase j := mem_erase.mpr ⟨lt.ne,all' i lt⟩
    rw [←e] at h; exact not_mem_erase _ _ h
  have notGt : ¬j<i := by
    intro lt
    have h : j∈s.erase i := mem_erase.mpr ⟨lt.ne,all j lt⟩
    rw [e] at h; exact not_mem_erase _ _ h
  have ij := le_antisymm (le_of_not_gt notGt) (le_of_not_gt notLt)
  subst j
  exact ⟨rfl,(insert_erase is).symm.trans ((congrArg (insert i) e).trans (insert_erase jt))⟩

theorem erase_initial_surjective {F : Family n} (shift : Shifted F) {u : Finset (Fin n)}
    (hu : u∈∂ F) : ∃ s∈F, ∃ i∈initials s, s.erase i=u := by
  classical
  obtain ⟨t,ht,j,jt,rfl⟩ := mem_shadow_iff.mp hu
  let u := t.erase j
  have missing : (univ \ u).Nonempty := ⟨j,mem_sdiff.mpr ⟨mem_univ _,not_mem_erase _ _⟩⟩
  let i := (univ \ u).min' missing
  have im : i∉u := (mem_sdiff.mp (min'_mem _ missing)).2
  have low {a} (h : a∉u) : i≤a := min'_le _ _ (mem_sdiff.mpr ⟨mem_univ _,h⟩)
  have ij : i≤j := low (not_mem_erase _ _)
  have S : insert i u ∈ F := by
    rcases ij.eq_or_lt with eq|lt
    · simpa [eq,u,insert_erase jt] using ht
    · apply shift t ht j jt i lt
      intro h; exact im (mem_erase.mpr ⟨lt.ne,h⟩)
  refine ⟨insert i u,S,i,mem_initials.mpr ⟨mem_insert_self ..,?_⟩,erase_insert im⟩
  intro a lt
  apply mem_insert_of_mem
  by_contra bad; exact (not_le_of_gt lt) (low bad)

theorem shadow_card (F : Family n) (shift : Shifted F) :
    (∂ F).card=∑ s∈F, (initials s).card := by
  classical
  rw [←card_sigma]
  symm
  apply card_bij (fun p _ => p.1.erase p.2)
  · intro p hp
    obtain ⟨s,i⟩ := p
    obtain ⟨sF,iS⟩ := mem_sigma.mp hp
    exact mem_shadow_iff.mpr ⟨s,sF,i,(mem_initials.mp iS).1,rfl⟩
  · rintro ⟨s,i⟩ hp ⟨t,j⟩ hq eq
    obtain ⟨ij,st⟩ := erase_initial_injective (mem_sigma.mp hp).2 (mem_sigma.mp hq).2 eq
    change i=j at ij; change s=t at st
    subst t; subst j; rfl
  · intro u hu
    obtain ⟨s,sF,i,iS,eq⟩ := erase_initial_surjective shift hu
    exact ⟨⟨s,i⟩,mem_sigma.mpr ⟨sF,iS⟩,eq⟩

/-- Among shifted families of the same rank, a colex initial segment has the
least total number of deletable initial vertices. -/
theorem minimal_initials {F L : Family n} {k : ℕ}
    (shiftF : Shifted F) (shiftL : Shifted L) (rank : (F : Set (Finset (Fin n))).Sized k)
    (size : L.card ≤ F.card) (colex : Colex.IsInitSeg L k) :
    (∑ s∈L, (initials s).card) ≤ ∑ s∈F, (initials s).card := by
  rw [←shadow_card _ shiftL,←shadow_card _ shiftF]
  exact Finset.kruskal_katona (𝒜:=F) (𝒞:=L) rank size colex

#print axioms shadow_card
#print axioms minimal_initials
end FourShadow
