import TreeThree.Shift
import TreeThree.Initial

/-!
The argument of Barstein's FourLex.upper_min in an arbitrary positive
number of variables. We reuse the dimension-independent compression,
stable shadow count and Kruskal–Katona lemmas from the imported sources.
-/
namespace GeneralLex
open Finset MonomialShadow Bars
attribute [-instance] instDecidableEqFin

variable {k d : ℕ}

theorem stable_shadow (F : Family (k+1)) (hom : Homogeneous d F) (stable : Stable F) :
    (upper F).card = F.card + ∑ s ∈ family F hom, (FourShadow.initials s).card := by
  classical
  have inj : Set.InjOn (fun x : {x // x ∈ F} => bits x.val (hom _ x.property)) F.attach :=
    fun _ _ _ _ e => Subtype.ext (bits_inj e)
  rw [upper_card _ stable,family,sum_image (fun _ ha _ hb eq => inj ha hb eq)]
  calc
    (∑ x ∈ F, (ends x).card) = ∑ z ∈ F.attach, (ends z.val).card := (sum_attach ..).symm
    _ = ∑ z ∈ F.attach, (1 + (FourShadow.initials (bits z.val (hom _ z.property))).card) := by
      apply sum_congr rfl
      intro z _
      exact encoding_count z.val (hom _ z.property)
    _ = _ := by rw [sum_add_distrib]; simp

theorem macaulay (k : ℕ) : Macaulay (k+1) := by
  classical
  intro d F L hf hl size
  have mass (x : Exps (k+1)) : StableCompression.mass (fun _ => 1) x = degree x := by
    simp [StableCompression.mass,Bars.sum]
  obtain ⟨G,sg,dg,cg,ug⟩ := StableCompression.existence d F
    (fun x h => (mass x).trans (hf x h))
  have hg : Homogeneous d G := fun x h => (mass x).symm.trans (dg x h)
  have sl := stable_top hl
  have compare := FourShadow.minimal_initials (shifted hg sg) (shifted hl.1 sl)
    (family_rank G hg) (by rw [family_card,family_card,cg]; exact size) (family_colex L hl)
  apply le_trans _ ug
  rw [stable_shadow L hl.1 sl,stable_shadow G hg sg,cg]
  exact Nat.add_le_add size compare

#print axioms macaulay
end GeneralLex
