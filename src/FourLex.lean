import BarShadow
import BarShifting

/-! Sharp four-variable Macaulay upper-shadow comparison. The proof compresses
arbitrary monomials into a stable family, reverses its three bars, and applies
ordinary Kruskal–Katona to its squarefree shadow. -/
namespace FourLex
open Finset MonomialShadow LexDegree BarCoordinates
attribute [-instance] instDecidableEqFin

theorem mass_degree (x : Exps 4) : StableCompression.mass (fun _ => 1) x=degree x := by
  classical
  have univ4 : (univ : Finset (Fin 4))={0,1,2,3} := by
    ext i; simp only [mem_univ,mem_insert,mem_singleton,true_iff]; exact fin4 i
  simp [StableCompression.mass,univ4,degree,Nat.add_assoc]

theorem stable_shadow (F : Family 4) (hom : Homogeneous d F) (stable : Stable F) :
    (upper F).card=F.card+∑ s∈family F hom, (FourShadow.initials s).card := by
  classical
  have inj : Set.InjOn (fun x : {x // x∈F} => (encode x.val (hom _ x.property)).set) F.attach :=
    card_image_iff.mp ((family_card F hom).trans (card_attach (s:=F)).symm)
  rw [upper_card _ stable,family,sum_image (fun _ ha _ hb eq => inj ha hb eq)]
  calc (∑ x∈F, (ends x).card) = ∑ z∈F.attach, (ends z.val).card := (sum_attach ..).symm
       _ = ∑ z∈F.attach, (1+(FourShadow.initials (encode z.val (hom _ z.property)).set).card) := by
          apply sum_congr rfl; intro z _; exact BarShadow.encoding_count _ _
       _ = _ := by rw [sum_add_distrib]; simp

/-- For each fixed degree, among all equally large four-variable monomial
families a lex upper segment has smallest upper shadow. The comparison also
holds for a smaller lex upper segment, as needed between successive cuts. -/
theorem upper_min {d : ℕ} (F L : Family 4) (hf : Homogeneous d F) (hl : Top d L)
    (size : L.card≤F.card) : (upper L).card≤(upper F).card := by
  classical
  obtain ⟨G,sg,dg,cg,ug⟩ := StableCompression.existence d F (fun x h => (mass_degree x).trans (hf x h))
  have hg : Homogeneous d G := fun x h => (mass_degree x).symm.trans (dg x h)
  have sl := BarShifting.stable_top hl
  have compare := FourShadow.minimal_initials (BarShifting.shifted hg sg) (BarShifting.shifted hl.1 sl)
    (family_rank G hg) (by rw [family_card,family_card,cg]; exact size) (family_colex L hl)
  apply le_trans _ ug
  rw [stable_shadow L hl.1 sl,stable_shadow G hg sg,cg]
  exact Nat.add_le_add size compare

#print axioms upper_min
end FourLex
