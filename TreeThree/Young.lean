import TreeThree.YoungTriple

/-! A first partition of weight at most four can be enlarged to one
of 4, 31, 22, 211 or 1111. The surviving game is controlled by at most
fifteen decreasing lines. Neither exact weight nor optimal play is
required. -/
namespace TreeThree.Young

private theorem zeroCol {p : Part} {n : Nat} (h : row p 0 ≤ n) : col p n = 0 :=
  Nat.eq_zero_of_not_pos (fun a => Nat.not_le_of_gt (transpose.mp a) h)

private theorem after {p : Part} {xs : List Part} (ok : Play 4 (p::xs)) :
    xs.length ≤ 196602 := by
  have price := (partialMass p 5).trans ok.1
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add] at price
  have a := rowDown p (by decide : 0 ≤ 1)
  have b := rowDown p (by decide : 1 ≤ 2)
  have c := rowDown p (by decide : 2 ≤ 3)
  have d := rowDown p (by decide : 3 ≤ 4)
  have e : row p 4 = 0 := by omega
  have no (q) (m : q ∈ xs) (h : row p 0 ≤ row q 0) (k : row p 1 ≤ row q 1)
      (l : row p 2 ≤ row q 2) (u : row p 3 ≤ row q 3) : False := by
    apply ok.2.1 _ m
    apply rowReflect
    rintro (_|_|_|_|i)
    · exact h
    · exact k
    · exact l
    · exact u
    exact (rowDown p (by omega : 4 ≤ i+4)).trans (e.le.trans (Nat.zero_le _))
  by_cases one : row p 1 = 0
  · apply cols.triple ok.2.2
    intro q m
    apply zeroCol
    by_contra! bad
    exact no q m (by omega) (by omega) (by omega) (by omega)
  by_cases two : row p 2 = 0
  · by_cases small : row p 1 ≤ 1
    · apply pairLine cols rows ok.2.2
      intro q m
      by_cases last : row q 1 = 0
      · exact .inr last
      left
      apply zeroCol
      by_contra! bad
      exact no q m (by omega) (by omega) (by omega) (by omega)
    apply hooks ok.2.2
    intro q m
    by_contra! bad
    have := rowDown q (by decide : 0 ≤ 1)
    exact no q m (by omega) (by omega) (by omega) (by omega)
  by_cases three : row p 3 = 0
  · apply pairLine rows cols ok.2.2
    intro q m
    by_cases short : row q 2 = 0
    · exact .inl short
    right
    apply zeroCol
    by_contra! bad
    have := rowDown q (by decide : 1 ≤ 2)
    exact no q m (by omega) (by omega) (by omega) (by omega)
  apply rows.triple ok.2.2
  intro q m
  change row q 3 = 0
  by_contra bad
  have := rowDown q (by decide : 0 ≤ 1)
  have := rowDown q (by decide : 1 ≤ 2)
  have := rowDown q (by decide : 2 ≤ 3)
  exact no q m (by omega) (by omega) (by omega) (by omega)

theorem bound {xs : List Part} (ok : Play 4 xs) : xs.length ≤ 196603 := by
  cases xs with
  | nil => decide
  | cons p xs => exact Nat.succ_le_succ (after ok)

#print axioms bound
end TreeThree.Young
