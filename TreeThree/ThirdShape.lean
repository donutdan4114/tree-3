import TreeThree.JointPack
import TreeThree.StarList

/-! After the all-J second triple, a marked third triple that cannot
embed in any [B,J,T] with T small enough and missing B has two possible
shapes. The sole extra vertex must lie in the arm containing B. -/
noncomputable section
namespace TreeThree.ThirdShape
open TreeResearch
open ProfileTrees (E)
open RayShape (bush up upSize bushSize)
open StarWarm (A B J)
open UnaryWarm (bSize jSize)
open QuadPhase (Trio Match cost)
open MixOrder (Both)
variable {x : Trio} {k : Nat}

theorem longer (k : Nat) : E (J k) (StarForms.Elong (k+2)) := by
  apply RayShape.align Fin.castSucc (Fin.castSucc_injective _)
  intro i
  cases i using Fin.cases with
  | zero => exact ProfileTrees.law.refl _
  | succ i => exact RayShape.tipIn _

theorem pick (hk : 6 ≤ k) (p : cost x ≤ 3*k+10) (all : StarSpare.High (A k) x)
    (mark : JointPack.Marked k x) (a : ¬ Match ![B k,B k,A k] x)
    (b : ¬ Match ![J k,J k,J k] x)
    (m : ∀ T : Tree 1, ¬ E (B k) T → T.n ≤ 3*k+10 → ¬ Match x ![B k,J k,T]) :
    Both x ![bush (k+3),J k,J k] ∨ Both x ![up (B k),J k,J k] := by
  have lacking : ∃ i, ¬ E (J k) (x i) := by
    by_contra! h
    apply b
    refine ⟨id,Function.injective_id,?_⟩
    intro i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact h 0
    · exact h 1
    exact h 2
  obtain ⟨i,n⟩ := lacking
  have w := (mark i).resolve_right n
  obtain ⟨T,U,g⟩ := MixOrder.orient x i
  have h := all.map g.1
  have t : ¬ E (B k) T := fun z =>
    a (TrioNext.law.trans (MixOrder.vec w z (h 2)) g.2)
  have u : ¬ E (B k) U := fun z =>
    a (TrioNext.law.trans (MixOrder.either w (.inr ⟨z,h 1⟩)) g.2)
  have l : E (J k) T := (mark.map g.1 1).resolve_left t
  have r : E (J k) U := (mark.map g.1 2).resolve_left u
  rw [g.price] at p
  have sw := ProfileTrees.mono w
  have sl := ProfileTrees.mono l
  have sr := ProfileTrees.mono r
  rw [bSize] at sw
  rw [jSize] at sl sr
  have larger : k+3 < (x i).n := by
    by_contra! small
    have rev := TrioNext.reverse w (by rw [bSize]; omega)
    by_cases eq : T.n = k+3
    · exact m U u (by omega) (TrioNext.law.trans g.1 (MixOrder.vec rev
        (TrioNext.reverse l (by rw [jSize]; omega)) (ProfileTrees.law.refl _)))
    exact m T t (by omega) (TrioNext.law.trans g.1 (MixOrder.either rev
      (.inr ⟨ProfileTrees.law.refl _,TrioNext.reverse r (by rw [jSize]; omega)⟩)))
  have l' := TrioNext.reverse l (by rw [jSize]; omega)
  have r' := TrioNext.reverse r (by rw [jSize]; omega)
  have make (S : Tree 1) (e : E (x i) S) (z : S.n = k+4) : Both x ![S,J k,J k] :=
    ⟨TrioNext.law.trans g.1 (MixOrder.vec e l' r'),
      TrioNext.law.trans (MixOrder.vec (TrioNext.reverse e (by omega)) l r) g.2⟩
  have size : (x i).n = (B k).n+1 := by rw [bSize]; omega
  rcases StarForms.classify (by omega : 2 ≤ k+2) w size with z|z|z
  · exact .inl (make _ z (by rw [bushSize]; omega))
  · exact .inr (make _ z (by rw [upSize,bSize]; omega))
  have e := TrioNext.reverse z (size.trans (StarForms.elongatedSize (by omega : 2 ≤ k+2)).symm)
  exact (n (ProfileTrees.law.trans (longer _) e)).elim

#print axioms longer
#print axioms pick
end TreeThree.ThirdShape
end
