import TreeThree.TagTailThin
import TreeThree.RayAllocate

/-! Two genuinely variable arms create two distinct survivor shapes
at every rank from b+2 through the current allowance minus two. -/
namespace TreeThree.TagTail
open TreeResearch TrioNext
open QuadPhase (Trio Match cost Play)
open TrioMore (Pair Three pair triple)
open Profile (Present)
open ProfileTrees (E)
variable {x y z : Trio} {xs pre tail : List Trio} {t s b k : Nat} {P : Trio → Prop}
variable {i j : Fin 3} {A B : Tree 1}

open RayShape (squares twoSizes)

def room (x : Trio) (i : Fin 3) := (x i).n - 3

theorem roomTotal (r : Rule P b) (a : P x) : (∑ i, room x i) + b = cost x := by
  simp [Fin.sum_univ_succ,room,cost]
  rcases r with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨l,v,w⟩ := a
    have h := w 0
    have i := w 1
    have j := w 2
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) l with rfl|rfl|rfl <;> omega
  have h := a 0
  have i := a 1
  have j := a 2
  omega

theorem trimRoom (pr : Prunable P b) (a : Live P pre x)
    {u : Fin 3 → Nat} (fit : ∀ i, u i ≤ room x i) :
    ∃ y, Live P pre y ∧ room y = u := by
  obtain ⟨d,_,h,g⟩ := pr x a.1
  let m (i) := min (x i).n 3 + u i
  have size (i) : d i ≤ m i ∧ m i ≤ (x i).n ∧ m i - 3 = u i := by
    have := h i
    have z := fit i
    unfold room at z
    unfold m
    omega
  choose y e f using fun i => trim (x i) ((h i).1.trans (size i).1) (size i).2.1
  have sub : Match y x := ⟨id,Function.injective_id,f⟩
  exact ⟨y,⟨g y (fun i => by rw [e]; exact ⟨(size i).1,(size i).2.1⟩),
    fun z mem rel => a.2 _ mem (law.trans rel sub)⟩,
    funext fun i => by unfold room; rw [e]; exact (size i).2.2⟩

theorem energy (e : Match x y) : squares (room x) ≤ squares (room y) := by
  obtain ⟨f,inj,h⟩ := e
  let p := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  unfold squares
  rw [← Equiv.sum_comp p (fun i => room y i ^ 2)]
  exact Finset.sum_le_sum (fun i _ => Nat.pow_le_pow_left
    (Nat.sub_le_sub_right (ProfileTrees.mono (h i)) 3) 2)

theorem twoArms (wide : Wide 4 x) (big : 4 ≤ ∑ i, room x i) :
    ∃ i j, i ≠ j ∧ 2 ≤ room x i ∧ 1 ≤ room x j ∧ room x j ≤ room x i := by
  obtain ⟨i,h⟩ : ∃ i, 2 ≤ room x i := by
    by_contra! no
    have a := no 0
    have c := no 1
    have d := no 2
    simp [Fin.sum_univ_succ] at big
    omega
  obtain ⟨j,ne,m⟩ : ∃ j, i ≠ j ∧ 1 ≤ room x j := by
    obtain ⟨u,v,uv,a,c⟩ := wide
    by_cases e : i=u
    · subst u
      exact ⟨v,uv,by unfold room; omega⟩
    exact ⟨u,e,by unfold room; omega⟩
  by_cases le : room x j ≤ room x i
  · exact ⟨i,j,ne,h,m,le⟩
  exact ⟨j,i,ne.symm,by omega,by omega,by omega⟩

theorem Thin.narrow (thin : Thin k (Live P pre)) (r : Rule P b) (lo : b+2 ≤ k)
    (a : Live P pre x) (hi : k+2 ≤ cost x) : ¬ Wide 4 x := by
  intro w
  have sum := roomTotal r a.1
  obtain ⟨i,j,ne,big,pos,order⟩ := twoArms w (by omega)
  obtain ⟨u,v,uf,vf,us,vs,lt⟩ :=
    twoSizes (room x) ne big pos order (by omega : 2 ≤ k-b) (by omega)
  obtain ⟨y,c,e⟩ := trimRoom r.prune a uf
  obtain ⟨z,d,f⟩ := trimRoom r.prune a vf
  have m := roomTotal r c.1
  have n := roomTotal r d.1
  rw [e,us] at m
  rw [f,vs] at n
  have le := energy (thin c d (by omega) (by omega))
  rw [e,f] at le
  exact Nat.not_le_of_gt lt le

#print axioms Thin.narrow
end TreeThree.TagTail
