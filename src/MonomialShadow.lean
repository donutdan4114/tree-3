import Mathlib.Combinatorics.SetFamily.KruskalKatona

/-! Cardinality of the upper shadow of a family closed under moving a single
factor towards a lower index. The canonical parent divides by the last variable
in the support. All coordinates and sets are finite. -/
namespace MonomialShadow
open Finset
attribute [-instance] instDecidableEqFin

abbrev Exps (k : ℕ) := Fin k → ℕ
abbrev Family (k : ℕ) := Finset (Exps k)
def bump (x : Exps k) (j : Fin k) : Exps k := fun i => x i + if i=j then 1 else 0
def move (x : Exps k) (j i : Fin k) : Exps k :=
  fun v => (x v - if v=j then 1 else 0) + if v=i then 1 else 0

def Stable (F : Family k) : Prop :=
  ∀ x∈F, ∀ i j, i<j → 0<x j → move x j i ∈ F

noncomputable def upper (F : Family k) : Family k := by
  classical exact F.biUnion (fun x => univ.image (bump x))

noncomputable def ends (x : Exps k) : Finset (Fin k) := by
  classical exact univ.filter (fun i => ∀ j, i<j → x j=0)

theorem mem_upper {F : Family k} {y} : y∈upper F ↔ ∃ x∈F, ∃ i, bump x i=y := by
  classical simp [upper]

theorem mem_ends {x : Exps k} {i : Fin k} : i∈ends x ↔ ∀ j, i<j → x j=0 := by
  classical simp [ends]

theorem bump_move (x : Exps k) {i j : Fin k} (lt : i<j) (pos : 0<x j) :
    bump (move x j i) j=bump x i := by
  funext v
  by_cases vj : v=j
  · subst v
    simp [move,bump,lt.ne.symm]; omega
  · simp [move,bump,vj]

theorem unique_parent {x z : Exps k} {i j : Fin k} (e : bump x i=bump z j)
    (a : i∈ends x) (b : j∈ends z) : i=j ∧ x=z := by
  have both {x z : Exps k} {i j : Fin k} (e : bump x i=bump z j) (s : i∈ends x) : ¬i<j := by
    intro lt; have eq := congrFun e j
    simp [bump,lt.ne.symm,mem_ends.mp s j lt] at eq
  have ij : i=j := le_antisymm (le_of_not_gt (both e.symm b)) (le_of_not_gt (both e a))
  subst j
  refine ⟨rfl,?_⟩
  funext v; exact Nat.add_right_cancel (congrFun e v)

theorem last_parent {F : Family k} (h : Stable F) {y : Exps k} (hy : y∈upper F) :
    ∃ x∈F, ∃ i∈ends x, bump x i=y := by
  classical
  obtain ⟨z,hz,j,rfl⟩ := mem_upper.mp hy
  let y := bump z j
  let indices := univ.filter (fun i : Fin k => ∃ x∈F, bump x i=y)
  have mem (i) : i∈indices ↔ ∃ x∈F, bump x i=y := by simp [indices]
  have nonempty : indices.Nonempty := ⟨j,(mem j).mpr ⟨z,hz,rfl⟩⟩
  let i := indices.max' nonempty
  obtain ⟨x,hx,eq⟩ := (mem i).mp (max'_mem _ nonempty)
  refine ⟨x,hx,i,mem_ends.mpr ?_,eq⟩
  intro l lt
  by_contra ne
  have positive := Nat.pos_of_ne_zero ne
  have better := h x hx i l lt positive
  have inside : l∈indices := (mem l).mpr ⟨_,better,(bump_move _ lt positive).trans eq⟩
  exact (not_le_of_gt lt) (le_max' _ _ inside)

theorem upper_card (F : Family k) (h : Stable F) : (upper F).card=∑ x∈F, (ends x).card := by
  classical
  rw [←card_sigma]; symm
  apply card_bij (fun p _ => bump p.1 p.2)
  · rintro ⟨x,i⟩ hp
    exact mem_upper.mpr ⟨x,(mem_sigma.mp hp).1,i,rfl⟩
  · rintro ⟨x,i⟩ hp ⟨y,j⟩ hq eq
    obtain ⟨ij,xy⟩ := unique_parent eq (mem_sigma.mp hp).2 (mem_sigma.mp hq).2
    change i=j at ij; change x=y at xy
    subst j; subst y; rfl
  · intro y hy
    obtain ⟨x,hx,i,hi,eq⟩ := last_parent h hy
    exact ⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,hi⟩,eq⟩

#print axioms upper_card
end MonomialShadow
