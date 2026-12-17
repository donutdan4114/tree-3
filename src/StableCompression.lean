import CoordinateCompression

namespace StableCompression
open Finset MonomialShadow CoordinateCompression
attribute [-instance] instDecidableEqFin

def mass (w : Fin k → ℕ) (x : Exps k) := ∑ v, w v*x v
def energy (F : Family k) := ∑ x∈F, mass Fin.val x

private theorem add_mass (w : Fin k → ℕ) (x : Exps k) (i : Fin k) (t : ℕ) :
    mass w (fun v => x v + if v=i then t else 0)=mass w x+w i*t := by
  classical
  simp [mass,Nat.mul_add,Finset.sum_add_distrib,mul_ite]

private noncomputable def lost (i j : Fin k) (F : Family k) (x : Exps k) := x j-rank (slots i j F x) (x j)

private theorem conservation {i j : Fin k} (h : i<j) (F : Family k) (x : Exps k) :
    (fun v => compressAt i j F x v + if v=j then lost i j F x else 0) =
    (fun v => x v + if v=i then lost i j F x else 0) := by
  funext v
  have le := rank_le (slots i j F x) (x j)
  by_cases vi : v=i <;> by_cases vj : v=j <;>
    simp [compressAt,put,lost,vi,vj,h.ne,h.ne.symm] <;> omega

private theorem mass_balance {i j : Fin k} (h : i<j) (F : Family k) (x : Exps k)
    (w : Fin k → ℕ) :
    mass w (compressAt i j F x)+w j*lost i j F x=mass w x+w i*lost i j F x := by
  have eq := congrArg (mass w) (conservation h F x)
  simpa only [add_mass] using eq

theorem degree_same {i j : Fin k} (h : i<j) (F : Family k) (x : Exps k) :
    mass (fun _ => 1) (compressAt i j F x)=mass (fun _ => 1) x :=
  Nat.add_right_cancel (mass_balance h F x (fun _ => 1))

private theorem lower_energy {i j : Fin k} (h : i<j) (F : Family k)
    (change_ : compress i j F≠F) : energy (compress i j F)<energy F := by
  classical
  have changeSome : ∃ x∈F, compressAt i j F x≠x := by
    by_contra bad
    simp only [not_exists,not_and,not_not] at bad
    apply change_
    ext z
    constructor
    · intro hz; obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      simpa [bad x hx] using hx
    · intro hz; exact mem_image.mpr ⟨z,hz,bad z hz⟩
  have inj := card_image_iff.mp (card_compress h.ne F)
  unfold energy compress
  rw [sum_image (by intro a ha b hb eq; exact inj ha hb eq)]
  apply sum_lt_sum
  · intro x _
    have bal := mass_balance h F x Fin.val
    have le := Nat.mul_le_mul_right (lost i j F x) (Nat.le_of_lt h)
    omega
  · obtain ⟨x,hx,neq⟩ := changeSome
    refine ⟨x,hx,?_⟩
    have gap : 0<lost i j F x := by
      by_contra bad
      have z : lost i j F x=0 := by omega
      apply neq; apply key_ext (afterKey h.ne F x)
      rw [afterSlot h.ne]; unfold lost at z; have := rank_le (slots i j F x) (x j); omega
    have bal := mass_balance h F x Fin.val
    have strict := Nat.mul_lt_mul_of_pos_right (show i.val<j.val from h) gap
    omega

private theorem key_move {i j : Fin k} (h : i<j) (x : Exps k) (pos : 0<x j) :
    key i j (move x j i)=key i j x := by
  funext v
  by_cases vi : v=i <;> by_cases vj : v=j <;> simp [key,move,vi,vj,h.ne,h.ne.symm] <;> omega

theorem closed_pair {i j : Fin k} (h : i<j) (F : Family k) {x : Exps k}
    (hx : x∈compress i j F) (pos : 0<x j) : move x j i∈compress i j F := by
  have bound := (in_compress h.ne).mp hx
  apply (in_compress h.ne).mpr
  rw [slots_congr F (key_move h x pos)]
  simp [move,h.ne.symm]; omega

/-- Every homogeneous level family admits a Borel-stable family of the same
degree and cardinality, with no larger upper shadow. No assertion about
the global antichain or optimal play is assumed. -/
theorem existence (d : ℕ) (F : Family k) (degree : ∀ x∈F, mass (fun _ => 1) x=d) :
    ∃ G : Family k, Stable G ∧ (∀ x∈G, mass (fun _ => 1) x=d) ∧
      G.card=F.card ∧ (upper G).card≤(upper F).card := by
  classical
  induction e : energy F using Nat.strongRecOn generalizing F with
  | ind e ih =>
    by_cases ready : Stable F
    · exact ⟨F,ready,degree,rfl,le_rfl⟩
    unfold Stable at ready
    push_neg at ready
    obtain ⟨x,hx,i,j,lt,pos,bad⟩ := ready
    let C := compress i j F
    have ne : C≠F := by
      intro eq; apply bad
      rw [←eq] at hx ⊢; exact closed_pair lt F hx pos
    have hom (y) (hy : y∈C) : mass (fun _ => 1) y=d := by
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact (degree_same lt F z).trans (degree z hz)
    obtain ⟨G,sg,hg,size,shadow⟩ := ih (energy C) (e ▸ lower_energy lt F ne) C hom rfl
    exact ⟨G,sg,hg,size.trans (card_compress lt.ne F),shadow.trans (upper_le lt.ne F)⟩

#print axioms existence
end StableCompression
