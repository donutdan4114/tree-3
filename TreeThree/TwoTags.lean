import TreeThree.Recode
import TreeThree.Cuts

/-!
A pivot in one of the first two classes excludes comparable vectors in
its own class and in the third class. Apply the one-class recoding twice.
The first deletion leaves the third class at index one. The second
deletion gives that class its own block of j deficiency labels.
-/

namespace TreeThree.TwoTags
open Classes

theorem ending {m j : Nat} {x : Cell} {xs : List Cell}
    (dim : x.vec.length = m) (low : x.id < 2) (fee : cost x ≤ j)
    (ok : play (j+1) xs) (range : fitsRoom m 3 0 xs)
    (avoid : ∀ y ∈ xs, (y.id = x.id ∨ y.id = 2) → ¬CombReplay.fits x.vec y.vec) :
    ∃ ys, play (j+1) ys ∧ fitsRoom m 1 (2*j) ys ∧ ys.length = xs.length := by
  let b : Cell := ⟨1,x.vec⟩
  have first (y) (hy : y ∈ xs) :=
    recode_ok (k:=2) dim (by omega) fee (range y hy)
      (fun h => avoid y hy (Or.inl h.1.symm) h.2)
  have second (y) (hy : y ∈ xs) : ¬below b (recode x 0 y) := by
    intro cmp
    have len := sameLength cmp.2
    have wide : y.vec.length = x.vec.length := by
      rcases range y hy with a|a <;> omega
    by_cases eq : y.id = x.id
    · have fail := avoid y hy (Or.inl eq)
      have shorter := (defect_ok wide.symm fail).2.1
      simp only [b, recode, if_pos wide, if_pos eq] at len
      omega
    · simp only [b, recode, if_pos wide, if_neg eq, below] at cmp
      have idx := cmp.1
      unfold skip at idx
      have third : y.id = 2 := by split at idx <;> omega
      exact avoid y hy (Or.inr third) cmp.2
  have last (y) (hy : y ∈ xs) :=
    recode_ok (x:=b) (k:=1) (l:=j) dim (show b.id < 2 from Nat.lt_succ_self 1) fee
      (by simpa using (first y hy).2.1) (second y hy)
  let f (y : Cell) := recode b j (recode x 0 y)
  refine ⟨xs.map f, Classes.transfer f ok ?_ ?_, ?_, List.length_map f⟩
  · intro y hy z hz cmp
    exact Classes.reflect (first y hy).1 (first z hz).1
      (Classes.reflect (last y hy).1 (last z hz).1 cmp)
  · intro y hy
    exact Nat.le_trans (last y hy).2.2 (first y hy).2.2
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    rw [Nat.two_mul]
    exact (last z hz).2.1

#print axioms ending
end TreeThree.TwoTags
