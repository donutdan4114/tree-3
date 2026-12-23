import TreeThree.OpeningBDSite
import TreeThree.OpeningOffset
import FundingShapes

/-! The F and G transfers share one construction. Group the vertices
of colour a under a new mark and recolour all old vertices one.
In the all-a case the mark is simply a new root. If there are no a
vertices it is a leaf at the old root. -/
namespace TreeThree.OpeningGroup
open TreeResearch Small Pairs Opening OpeningMark OpeningOffset
open OpeningBD (Site mapAnc)
open OpeningBD.Site (New)
open StandardTree (Anc refl anti)
open NativeAddresses (root above)

abbrev source (a b : Bit) : Pair := (edge a b,path b b a)
abbrev F := source 0 1
abbrev G := source 1 0

variable {a b : Bit} {S T : Bi} {P : Site S} {Q : Site T}

private theorem other {c : Bit} (ne : a ≠ b) (h : c ≠ a) : c = b := by
  rcases bit a with rfl|rfl <;> rcases bit b with rfl|rfl <;>
    rcases bit c with rfl|rfl <;> simp_all

private theorem subtree (ne : a ≠ b) (h : after hit (source a b) T)
    {i j : V T} (ij : Anc T i j) (ci : T.colour i = a) : T.colour j = a := by
  by_contra cj
  exact h.2.1 (edge_iff.mpr ⟨i,j,ci,other ne cj,ij,fun e => cj (e ▸ ci)⟩)

private theorem attachment (ne : a ≠ b) (h : after hit (source a b) T)
    {i j : V T} (ij : Anc T i j) (ci : T.colour i ≠ a) (cj : T.colour j = a) :
    Anc T i (root T) := by
  have cr := other ne (fun e => ci (subtree ne h (above T i) e))
  by_cases eq : root T = i
  · rw [eq]
    exact refl _
  exact (h.2.2 (path_iff.mpr ⟨_,_,_,cr,other ne ci,cj,⟨above T i,eq⟩,
    ⟨ij,fun e => ci (e.symm ▸ cj)⟩⟩)).elim

private theorem choose (ne : a ≠ b) (T : Bi) :
    ∃ P : Site T, P.base = root T ∧
      (after hit (source a b) T → ∀ x, P.under x ↔ T.colour x = a) := by
  classical
  by_cases h : after hit (source a b) T
  · exact ⟨⟨root T,fun x => T.colour x = a,fun anc => subtree ne h anc,
      fun _ => above ..,fun anc => attachment ne h anc⟩,rfl,fun _ _ => Iff.rfl⟩
  exact ⟨Site.leaf T (root T),rfl,fun k => (h k).elim⟩

noncomputable def group (P : Site T) := P.insert 0 (fun _ => 1)

theorem accepts (P : Site T) : after hit C (group P) := by
  apply unique_iff.mpr
  refine ⟨(0 : New T),?_⟩
  change ∀ x : New T, (P.insert 0 (fun _ => 1)).colour x = 0 ↔ x=0
  intro x
  cases x using Fin.cases <;> simp

private theorem noDepth (base : Q.base = root T) :
    ¬ E (path 1 1 0) (group Q) := by
  intro h
  obtain ⟨x,y,z,_,_,hz,xy,yz⟩ := path_iff.mp h
  have unique (k : New T) (hk : (group Q).colour k = 0) : k = 0 := by
    cases k using Fin.cases with
    | zero => rfl
    | succ i =>
      have c : (group Q).colour i.succ = 1 := Site.cs ..
      rw [c] at hk
      contradiction
  rw [unique z hz] at yz
  have only (k : New T) (le : Above (group Q) k (0 : New T)) : k = (root T).succ := by
    cases k using Fin.cases with
    | zero => exact (le.2 rfl).elim
    | succ i =>
      have low := ((Q.les0 i).mp ((Site.order ..).mp le.1)).2
      rw [base] at low
      rw [anti low (above T i)]
  exact xy.2 ((only _ (above_trans xy yz)).trans (only _ yz).symm)

/-- A changed meet was the root before grouping. -/
private theorem atRoot (base : Q.base = root T) {x y : V T}
    (split : Q.under x ∧ Q.under y ∧ ¬ Q.under (T.meet x y)) : T.meet x y = root T := by
  have a := Q.attach (StandardTree.left x y) split.2.2 split.1
  rw [base] at a
  exact anti a (above ..)

theorem readBack (targetBase : Q.base = root T)
    (input : ∀ i, P.under i ↔ S.colour i = a) (output : ∀ j, Q.under j ↔ T.colour j = a)
    (cmp : E (group P) (group Q)) : E S T := by
  obtain ⟨e⟩ := cmp
  have mark : e.f (0 : New S) = (0 : New T) := by
    have c : (group Q).colour (e.f (0 : New S)) = 0 :=
      (e.label _).trans (P.c0 ..)
    generalize e.f (0 : New S) = z at *
    change New T at z
    cases z using Fin.cases with
    | zero => rfl
    | succ i =>
      have a : (group Q).colour i.succ = 1 := Q.cs ..
      rw [a] at c
      contradiction
  have each (x : V S) : ∃ i : V T, e.f x.succ = i.succ := by
    have ne : e.f x.succ ≠ (0 : New T) := fun h => Fin.succ_ne_zero _ (e.inj (h.trans mark.symm))
    generalize e.f x.succ = z at *
    change New T at z
    cases z using Fin.cases with
    | zero => exact (ne rfl).elim
    | succ i => exact ⟨i,rfl⟩
  let g (i : V S) := (each i).choose
  have mapped (i : V S) : e.f i.succ = (g i).succ := (each i).choose_spec
  have member (x : V S) : Q.under (g x) ↔ P.under x := by
    have a : e.f ((group P).meet (0 : New S) x.succ) =
        (group Q).meet (0 : New T) (g x).succ := by rw [e.infimum,mark,mapped]
    rw [←Q.le0s,←P.le0s,Q.le_iff,P.le_iff]
    change (group Q).meet (0 : New T) (g x).succ = (0 : New T) ↔
      (group P).meet (0 : New S) x.succ = (0 : New S)
    rw [←a,←mark]
    exact ⟨e.inj,congrArg _⟩
  refine ⟨⟨g,?_,?_,?_⟩⟩
  · intro x y eq
    exact Fin.succ_inj.mp (e.inj ((mapped x).trans ((congrArg Fin.succ eq).trans (mapped y).symm)))
  · intro i
    exact sameBit ((output _).symm.trans ((member i).trans (input i)))
  · intro i j
    have h := e.infimum i.succ j.succ
    rw [mapped,mapped] at h
    change e.f (P.inf i.succ j.succ) = Q.inf (g i).succ (g j).succ at h
    rw [P.infss,Q.infss,Site.combine,Site.combine] at h
    split at h <;> split at h
    · rename_i left right
      have outside : ¬ Q.under (g (S.meet i j)) := fun k => left.2.2 ((member _).mp k)
      have anc := mapAnc e ((P.oldOrder 0 (fun _ => 1) _ _).mpr (StandardTree.left i j))
      rw [mapped,mapped] at anc
      have whereAt := Q.attach ((Q.oldOrder ..).mp anc) outside right.1
      rw [targetBase] at whereAt
      exact (anti whereAt (above T _)).trans (atRoot targetBase right).symm
    · rw [mark] at h
      exact (Fin.succ_ne_zero _ h.symm).elim
    · rw [mapped] at h
      exact (Fin.succ_ne_zero _ h).elim
    · rw [mapped] at h
      exact Fin.succ_inj.mp h

open FundingShapes (leaf fork unary)
open Patterns (realize)

/-- The mark is two or three edges below the root in each of the
five preliminary trees. In any group it is at depth at most one. -/
def front : List Bi :=
  [realize (unary 1 (unary 1 (unary 1 (leaf 0)))),
   realize (fork 1 (fork 1 (leaf 0) (leaf 1)) (leaf 1)),
   realize (unary 1 (fork 1 (leaf 0) (leaf 1))),
   realize (fork 1 (unary 1 (leaf 0)) (leaf 1)),
   path 1 1 0]

set_option maxHeartbeats 1000000 in
theorem early : test C 4 front = true := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem deep {U : Bi} (h : U ∈ front) : E (path 1 1 0) U := by
  have all : front.all (Alphabet.fits (path 1 1 0)) = true := by decide +kernel
  exact Alphabet.fits_iff.mp (List.all_eq_true.mp all _ h)

theorem transfer (ne : a ≠ b) : 5 + score hit (source a b) ≤ score hit C := by
  let site (T : Bi) := (choose ne T).choose
  refine offset (p:=source a b) (q:=C) front early (fun T => group (site T)) ?_
    (fun _ _ => accepts _) ?_ ?_
  · intro T _
    change T.n + 1 ≤ T.n + 5
    omega
  · rintro U hu T _ ⟨e⟩
    obtain ⟨f⟩ := deep hu
    exact noDepth (choose ne T).choose_spec.1 ⟨e.comp f⟩
  · intro S T hs ht
    exact readBack (choose ne T).choose_spec.1 ((choose ne S).choose_spec.2 hs)
      ((choose ne T).choose_spec.2 ht)

theorem fToC : 5 + score hit F ≤ score hit C := transfer (a:=0) (b:=1) (by decide)
theorem gToC : 5 + score hit G ≤ score hit C := transfer (a:=1) (b:=0) (by decide)

#print axioms readBack
#print axioms fToC
#print axioms gToC
end TreeThree.OpeningGroup
