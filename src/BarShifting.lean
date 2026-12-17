import BarCoordinates
import AdjacentShift
import StableCompression

namespace BarShifting
open Finset MonomialShadow LexDegree BarCoordinates
attribute [-instance] instDecidableEqFin

/-- Lowering the first, second, or third reversed bar one vacant step is
exactly an adjacent Borel move among the four monomial variables. -/
theorem shifted {F : Family 4} (h : Homogeneous d F) (stable : Stable F) :
    FourShadow.Shifted (family F h) := by
  classical
  apply AdjacentShift.complete
  intro s hs j hj i next vacant
  obtain ⟨x,hx,rfl⟩ := (family_mem h).mp hs
  let b := encode x (h x hx)
  change j∈b.set at hj; change i∉b.set at vacant
  have no := mt mem_set.mpr vacant
  have vals : b.a.val=x 3 ∧ b.b.val=x 3+1+x 2 ∧ b.c.val=x 3+1+x 2+1+x 1 := ⟨rfl,rfl,rfl⟩
  have ab := b.ab; have bc := b.bc
  rcases mem_set.mp hj with aj|bj|cj
  · subst j
    have xp : 0<x 3 := by omega
    let y := move x 3 2
    have hy : y∈F := stable x hx 2 3 (by decide) xp
    let t := encode y (h y hy)
    have ta : t.a=i := by apply Fin.ext; change y 3=_; simp [y,move]; omega
    have tb : t.b=b.b := by apply Fin.ext; change y 3+1+y 2=_; simp [y,move]; omega
    have tc : t.c=b.c := by apply Fin.ext; change y 3+1+y 2+1+y 1=_; simp [y,move]; omega
    refine (family_mem h).mpr ⟨y,hy,?_⟩
    change t.set=insert i (b.set.erase b.a)
    ext z; simp only [mem_set,mem_insert,mem_erase,ta,tb,tc]; omega
  · subst j
    have xp : 0<x 2 := by omega
    let y := move x 2 1
    have hy : y∈F := stable x hx 1 2 (by decide) xp
    let t := encode y (h y hy)
    have ta : t.a=b.a := by apply Fin.ext; change y 3=_; simp [y,move]; omega
    have tb : t.b=i := by apply Fin.ext; change y 3+1+y 2=_; simp [y,move]; omega
    have tc : t.c=b.c := by apply Fin.ext; change y 3+1+y 2+1+y 1=_; simp [y,move]; omega
    refine (family_mem h).mpr ⟨y,hy,?_⟩
    change t.set=insert i (b.set.erase b.b)
    ext z; simp only [mem_set,mem_insert,mem_erase,ta,tb,tc]; omega
  · subst j
    have xp : 0<x 1 := by omega
    let y := move x 1 0
    have hy : y∈F := stable x hx 0 1 (by decide) xp
    let t := encode y (h y hy)
    have ta : t.a=b.a := by apply Fin.ext; change y 3=_; simp [y,move]; omega
    have tb : t.b=b.b := by apply Fin.ext; change y 3+1+y 2=_; simp [y,move]; omega
    have tc : t.c=i := by apply Fin.ext; change y 3+1+y 2+1+y 1=_; simp [y,move]; omega
    refine (family_mem h).mpr ⟨y,hy,?_⟩
    change t.set=insert i (b.set.erase b.c)
    ext z; simp only [mem_set,mem_insert,mem_erase,ta,tb,tc]; omega

theorem stable_top {L : Family 4} (h : Top d L) : Stable L := by
  intro x hx i j ij pos
  have deg := h.1 x hx
  apply h.2 x hx
  · rcases fin4 i with rfl|rfl|rfl|rfl <;> rcases fin4 j with rfl|rfl|rfl|rfl <;>
      simp_all [degree,move] <;> omega
  · rcases fin4 i with rfl|rfl|rfl|rfl <;> rcases fin4 j with rfl|rfl|rfl|rfl <;>
      simp_all [leLex,move]

#print axioms shifted
#print axioms stable_top
end BarShifting
