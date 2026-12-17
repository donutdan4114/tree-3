import Std

namespace DeleteIndex
def skip (r : Fin n) (i : Fin (n-1)) : Fin n :=
  ⟨if i.val<r.val then i.val else i.val+1,by split <;> have := i.isLt <;> omega⟩

theorem miss (r : Fin n) (i : Fin (n-1)) : skip r i≠r := by
  intro eq; have v := congrArg Fin.val eq
  simp only [skip] at v
  split at v <;> omega

theorem skipInj (r : Fin n) {i j : Fin (n-1)} (eq : skip r i=skip r j) : i=j := by
  apply Fin.ext; have v := congrArg Fin.val eq
  simp only [skip] at v
  split at v <;> split at v <;> omega

def undo (r x : Fin n) (ne : x≠r) : Fin (n-1) :=
  ⟨if x.val<r.val then x.val else x.val-1,by
    have := x.isLt; have := r.isLt
    have nv : x.val≠r.val := fun h => ne (Fin.ext h)
    split <;> omega⟩

theorem back (r x : Fin n) (ne : x≠r) : skip r (undo r x ne)=x := by
  apply Fin.ext
  have nv : x.val≠r.val := fun h => ne (Fin.ext h)
  simp only [skip,undo]
  split <;> (repeat' split) <;> omega

end DeleteIndex
