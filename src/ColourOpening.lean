import StandardMaximum
import GlobalExchange
namespace ColourOpening
open TreeResearch StandardTree
def single (c : Fin q) : Tree q where
  n := 1
  nonempty := by decide
  meet _ _ := 0
  colour _ := c
  idem x := Subsingleton.elim _ _
  comm _ _ := rfl
  assoc _ _ _ := rfl
  ancestorsLinear _ _ _ _ _ := Or.inl (Subsingleton.elim _ _)

theorem hit (c : Fin q) (T : Tree q) :
    Nonempty (Embedding (single c) T) ↔ ∃ x, T.colour x=c := by
  constructor
  · rintro ⟨e⟩; exact ⟨e.f ⟨0,Nat.zero_lt_succ 0⟩,e.label _⟩
  · rintro ⟨x,h⟩
    exact ⟨⟨fun _ => x,fun {_ _} _ => Subsingleton.elim (α:=Fin 1) _ _,
             fun _ => h,fun _ _ => (T.idem x).symm⟩⟩

theorem fitsOne {T : Tree q} (size : T.n≤1) : ∃ c : Fin q, ∀ U : Tree q,
    Nonempty (Embedding T U) ↔ ∃ x, U.colour x=c := by
  let r : Fin T.n := ⟨0,T.nonempty⟩
  have eq (x y : Fin T.n) : x=y := by apply Fin.ext; have := x.isLt; have := y.isLt; omega
  refine ⟨T.colour r,fun U => ⟨fun ⟨e⟩ => ⟨e.f r,e.label r⟩,?_⟩⟩
  rintro ⟨u,hu⟩
  exact ⟨⟨fun _ => u,fun {_ _} _ => eq _ _,fun x => hu.trans (congrArg T.colour (eq r x)),
           fun _ _ => (U.idem u).symm⟩⟩

/-- The first turn in every actual nonempty play, with both legality directions. -/
theorem opening {T : Tree q} (fit : T.n≤1) :
    ∃ c : Fin q, ∀ xs, TreeLegal 1 (T::xs) ↔
       (∀ U∈xs, ∀ x, U.colour x≠c) ∧ TreeLegal 2 xs := by
  obtain ⟨c,exactHit⟩ := fitsOne fit
  refine ⟨c,fun xs => ⟨fun h => ⟨fun U hu x eq => h.2.1 U hu ((exactHit _).mpr ⟨x,eq⟩),h.2.2⟩,?_⟩⟩
  rintro ⟨avoids,tail⟩
  exact ⟨fit,fun U hu e => let ⟨x,h⟩ := (exactHit U).mp e; avoids U hu x h,tail⟩

/-- A longest play must have hit a pure tree of every surviving colour.
This statement uses the genuine maximum, and does not constrain its chronology. -/
theorem everyColour {xs : List (Tree q)} (h : TreeLegal 1 xs) (len : xs.length=TREE q)
    (c : Fin q) : ∃ T∈xs, ∀ x, T.colour x=c := by
  classical
  apply Classical.byContradiction; intro no
  have cross : ∀ T∈xs, ∀ U∈[single c], ¬Nonempty (Embedding T U) := by
    intro T ht U hu
    obtain rfl := List.mem_singleton.mp hu
    rintro ⟨e⟩
    exact no ⟨T,ht,fun x => (e.label x).symm⟩
  have tail : TreeLegal (1+xs.length) [single c] := ⟨by change 1≤1+_; omega,by simp,trivial⟩
  have play := DecimalExchange.join h tail cross
  have cap := (specification q).2 _ play
  simp [len] at cap; omega

#print axioms opening
#print axioms everyColour
end ColourOpening
