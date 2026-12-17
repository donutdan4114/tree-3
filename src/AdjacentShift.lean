import FourShadow
namespace AdjacentShift
open Finset FourShadow
attribute [-instance] instDecidableEqFin

def Neighbor (F : Family n) :=
  ∀ s∈F, ∀ j∈s, ∀ i : Fin n, i.val+1=j.val → i∉s → insert i (s.erase j)∈F

/-- Shifting one vacant step at a time suffices for arbitrary lowering of
one vertex. When the previous step is occupied, move that occupant first. -/
theorem complete {F : Family n} (single : Neighbor F) : Shifted F := by
  classical
  suffices go : ∀ d (s : Finset (Fin n)), s∈F → ∀ j∈s, ∀ i : Fin n,
      i<j → i∉s → j.val-i.val=d → insert i (s.erase j)∈F by
    intro s hs j hj i lt ni; exact go _ s hs j hj i lt ni rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro s hs j hj i lt ni D
    by_cases close : i.val+1=j.val
    · exact single s hs j hj i close ni
    let m : Fin n := ⟨j.val-1,by have := j.isLt; omega⟩
    have im : i<m := by change i.val<j.val-1; omega
    have mj : m<j := by change j.val-1<j.val; omega
    have next : m.val+1=j.val := by change j.val-1+1=j.val; omega
    by_cases hm : m∈s
    · let t := insert i (s.erase m)
      have ht : t∈F := ih (m.val-i.val) (by omega) s hs m hm i im ni rfl
      have jj : j∈t := mem_insert_of_mem (mem_erase.mpr ⟨mj.ne.symm,hj⟩)
      have mm : m∉t := by simp [t,im.ne.symm]
      have res := single t ht j jj m next mm
      have eq : insert m (t.erase j)=insert i (s.erase j) := by
        ext z
        by_cases zm : z=m <;> by_cases zi : z=i <;> by_cases zj : z=j <;>
          simp_all [t]
      exact eq ▸ res
    · let t := insert m (s.erase j)
      have ht : t∈F := single s hs j hj m next hm
      have mm : m∈t := mem_insert_self ..
      have ii : i∉t := by simp [t,im.ne,ni]
      have res := ih (m.val-i.val) (by omega) t ht m mm i im ii rfl
      have eq : insert i (t.erase m)=insert i (s.erase j) := by
        unfold t; rw [erase_insert (by simp [hm])]
      exact eq ▸ res

#print axioms complete
end AdjacentShift
