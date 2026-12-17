import MonomialShadow
namespace LexDegree
open Finset MonomialShadow
abbrev degree (x : Exps 4) := x 0+x 1+x 2+x 3
def leLex (x y : Exps 4) := x 0<y 0 ∨ x 0=y 0 ∧ (x 1<y 1 ∨ x 1=y 1 ∧ x 2≤y 2)
def Homogeneous (d : ℕ) (F : Family 4) := ∀ x∈F, degree x=d
def Top (d : ℕ) (L : Family 4) := Homogeneous d L ∧
  ∀ x∈L, ∀ y, degree y=d → leLex x y → y∈L

/-- The shadow of a complete lexicographic upper segment of homogeneous
four-variable monomials is again such a segment. The largest parent divides
by the rightmost variable. -/
def dropLast (x : Exps 4) : Exps 4 :=
  if 0<x 3 then fun i => if i=3 then x i-1 else x i
  else if 0<x 2 then fun i => if i=2 then x i-1 else x i
  else if 0<x 1 then fun i => if i=1 then x i-1 else x i
  else fun i => if i=0 then x i-1 else x i

theorem fin4 (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
  have := i.isLt
  omega

theorem bump_degree (x : Exps 4) (i : Fin 4) : degree (bump x i)=degree x+1 := by
  rcases fin4 i with rfl|rfl|rfl|rfl <;> simp [bump,degree] <;> omega

theorem le_refl (x : Exps 4) : leLex x x := Or.inr ⟨rfl,Or.inr ⟨rfl,le_rfl⟩⟩

theorem le_trans {x y z : Exps 4} (ab : leLex x y) (bc : leLex y z) : leLex x z := by
  simp only [leLex] at *; omega

theorem max_parent {x y : Exps 4} {v : Fin 4} (xy : bump x v=y) : leLex x (dropLast y) := by
  subst y
  rcases fin4 v with rfl|rfl|rfl|rfl <;> unfold dropLast <;> (repeat' split) <;> simp_all [leLex,bump]

theorem drop_degree {x : Exps 4} {d : ℕ} (pos : degree x=d+1) : degree (dropLast x)=d := by
  unfold dropLast; (repeat' split) <;> simp_all [degree] <;> omega

theorem recover {x : Exps 4} {d : ℕ} (h : degree x=d+1) : ∃ i, bump (dropLast x) i=x := by
  by_cases n3 : 0<x 3
  · refine ⟨3,?_⟩; funext v; rcases fin4 v with rfl|rfl|rfl|rfl <;> simp [dropLast,bump,n3]; omega
  by_cases n2 : 0<x 2
  · refine ⟨2,?_⟩; funext v; rcases fin4 v with rfl|rfl|rfl|rfl <;> simp [dropLast,bump,n3,n2]; omega
  by_cases n1 : 0<x 1
  · refine ⟨1,?_⟩; funext v; rcases fin4 v with rfl|rfl|rfl|rfl <;> simp [dropLast,bump,n3,n2,n1]; omega
  refine ⟨0,?_⟩; funext v; rcases fin4 v with rfl|rfl|rfl|rfl <;> simp [dropLast,bump,n3,n2,n1]
  unfold degree at h; omega

theorem dropMonotone {x y : Exps 4} (eq : degree x=degree y) (le : leLex x y) :
    leLex (dropLast x) (dropLast y) := by
  unfold degree at eq
  unfold leLex at le ⊢
  unfold dropLast
  split <;> (repeat' split) <;> simp at * <;> omega

theorem top_upper {L : Family 4} {d : ℕ} (h : Top d L) : Top (d+1) (upper L) := by
  constructor
  · intro y hy; obtain ⟨x,hx,i,rfl⟩ := mem_upper.mp hy
    rw [bump_degree,h.1 _ hx]
  · intro x hx y dy le
    obtain ⟨z,hz,i,rfl⟩ := mem_upper.mp hx
    have ex := h.1 z hz
    obtain ⟨j,eq⟩ := recover dy
    refine mem_upper.mpr ⟨dropLast y,h.2 z hz _ (drop_degree dy) ?_,j,eq⟩
    exact le_trans (max_parent rfl) (dropMonotone (by rw [bump_degree,ex,dy]) le)

#print axioms top_upper
end LexDegree
