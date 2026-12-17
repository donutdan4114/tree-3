import TreeThree.Core

/-!
Pass from arbitrary controlled bad sequences of homogeneous monomials to
strictly lexicographically decreasing ones, using Macaulay shadow comparison.
Each new pivot is the largest monomial outside the comparator's shadow.
-/

namespace GeneralLex
open MonomialShadow Finset
attribute [-instance] instDecidableEqFin

def Graded {k : ℕ} : ℕ → List (Exps k) → Prop
  | _, [] => True
  | d, x :: xs => degree x = d ∧ Graded (d+1) xs

private def rest (x : Exps (k+1)) : Exps k := fun i => x i.succ

private theorem split_deg (x : Exps (k+1)) : degree x = x 0 + degree (rest x) := by
  rw [degree, List.ofFn_succ, List.sum_cons]; rfl

private theorem rest_bump (x : Exps (k+1)) (i : Fin k) :
    rest (bump x i.succ) = bump (rest x) i := by
  funext j
  simp [bump, rest]

private theorem deg_bump (x : Exps k) (i : Fin k) : degree (bump x i) = degree x + 1 := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [split_deg, split_deg x]
    cases i using Fin.cases with
    | zero =>
      have eq : rest (bump x 0) = rest x := by funext j; simp [bump, rest]
      rw [eq]; simp [bump]; omega
    | succ i =>
      rw [rest_bump, ih]
      simp [bump, Nat.add_assoc, Ne.symm (Fin.succ_ne_zero i)]

private theorem part_le (x : Exps k) (i : Fin k) : x i ≤ degree x :=
  List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_ofFn.mpr ⟨i,rfl⟩)

private theorem trim {y : Exps k} {i : Fin k} (h : 0 < y i) : ∃ z, bump z i = y := by
  refine ⟨fun j => y j - if j = i then 1 else 0, ?_⟩
  funext j
  by_cases e : j = i
  · subst j; simp [bump]; omega
  · simp [bump, e]

/-- A vector lexicographically at or above a pivot and one degree higher
has a parent still at or above that pivot. -/
private theorem parent {k : ℕ} {x y : Exps k}
    (e : degree y = degree x + 1) (lex : leLex x y) :
    ∃ z i, bump z i = y ∧ leLex x z := by
  induction k with
  | zero => simp [degree] at e
  | succ k ih =>
    rw [split_deg, split_deg x] at e
    have lt : List.ofFn x < List.ofFn y := lt_of_le_of_ne lex (by
      intro eq; have h := List.ofFn_inj.mp eq; subst y; omega)
    rw [List.ofFn_succ, List.ofFn_succ] at lt
    by_cases eq : x 0 = y 0
    · rw [eq] at lt
      have tail : leLex (rest x) (rest y) := le_of_lt (List.lex_cons_iff.mp lt)
      obtain ⟨p, i, hp, hl⟩ := ih (by omega : degree (rest y) = degree (rest x) + 1) tail
      let z : Exps (k+1) := Fin.cons (α := fun _ => ℕ) (y 0) p
      have rz : rest z = p := by funext j; simp [z, rest]
      refine ⟨z, i.succ, ?_, ?_⟩
      · funext j
        cases j using Fin.cases with
        | zero => simp [bump, z, Ne.symm (Fin.succ_ne_zero i)]
        | succ j =>
          change rest (bump z i.succ) j = rest y j
          rw [rest_bump, rz, hp]
      · unfold leLex
        rw [List.ofFn_succ, List.ofFn_succ, eq]
        exact List.cons_le_cons _ (show leLex (rest x) (rest z) from rz.symm ▸ hl)
    · have first := lt_of_le_of_ne (List.head_le_of_lt lt) eq
      by_cases pos : ∃ i, 0 < rest y i
      · obtain ⟨i, hi⟩ := pos
        obtain ⟨z, hz⟩ := trim (show 0 < y i.succ from hi)
        have zero : z 0 = y 0 := by simpa [bump] using congrFun hz 0
        refine ⟨z, i.succ, hz, le_of_lt ?_⟩
        rw [List.ofFn_succ, List.ofFn_succ, zero]
        exact List.Lex.rel first
      · have tail : rest y = fun _ => 0 := by
          funext i; exact Nat.eq_zero_of_not_pos (fun h => pos ⟨i,h⟩)
        have low : degree (rest y) = 0 := by
          rw [tail]; simp [degree]
        obtain ⟨z, hz⟩ := trim (show 0 < y 0 by omega)
        have zero : z 0 + 1 = y 0 := by simpa [bump] using congrFun hz 0
        refine ⟨z, 0, hz, ?_⟩
        rcases lt_or_eq_of_le (by omega : x 0 ≤ z 0) with lt | same
        · apply le_of_lt
          rw [List.ofFn_succ, List.ofFn_succ]
          exact List.Lex.rel lt
        · have xz : x = z := by
            funext i
            cases i using Fin.cases with
            | zero => exact same
            | succ i =>
              have zy : z i.succ = rest y i := by simpa [rest,bump] using congrFun hz i.succ
              change rest x i = z i.succ
              rw [zy, tail]
              change rest x i = 0
              have b := part_le (rest x) i
              omega
          rw [xz]; exact le_refl _

private noncomputable def shell (k d : ℕ) : Family k := by
  classical
  exact (Fintype.piFinset (fun _ : Fin k => range (d+1))).filter (degree · = d)

private theorem mem_shell {d : ℕ} {x : Exps k} : x ∈ shell k d ↔ degree x = d := by
  classical
  simp only [shell, mem_filter, Fintype.mem_piFinset, mem_range]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  intro i
  exact Nat.lt_succ_of_le ((part_le x i).trans h.le)

private def Avoids (F : Family k) (xs : List (Exps k)) :=
  ∀ f ∈ F, ∀ x ∈ xs, ¬ ∀ i, f i ≤ x i

/-- The forbidden set F comes from the actual history. The comparator
forbids L, no larger than F. It is enough to re-establish this size
inequality at the next degree. The final clause records that every later
choice lies lexicographically below an available point at this degree. -/
private theorem dominate {k d : ℕ} (h : Macaulay k) {xs : List (Exps k)}
    (g : Graded d xs) (bad : xs.Pairwise (fun x y => ¬ ∀ i, x i ≤ y i))
    (F L : Family k) (hom : Homogeneous d F) (size : L.card ≤ F.card)
    (avoid : Avoids F xs) :
    ∃ ys : List (Exps k), Graded d ys ∧
      ys.Pairwise (fun x y => List.ofFn y < List.ofFn x) ∧ ys.length = xs.length ∧
      ∀ z ∈ ys, ∃ y, degree y = d ∧ y ∉ L ∧ leLex z y := by
  classical
  induction xs generalizing d F L with
  | nil => exact ⟨[], trivial, .nil, rfl, by simp⟩
  | cons x xs ih =>
    obtain ⟨dx, gtail⟩ := g
    obtain ⟨xbad, badtail⟩ := List.pairwise_cons.mp bad
    have fresh : x ∉ F := fun hx => avoid x hx x (by simp) (fun _ => le_rfl)
    have hF : Homogeneous d (insert x F) := by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact dx
      · exact hom _ hy
    have avail : (shell k d \ L).Nonempty := by
      have subset : insert x F ⊆ shell k d := fun y hy => mem_shell.mpr (hF y hy)
      have bound := card_le_card subset
      rw [card_insert_of_not_mem fresh] at bound
      obtain ⟨y, hy, out⟩ := exists_mem_not_mem_of_card_lt_card
        (show L.card < (shell k d).card by omega)
      exact ⟨y, mem_sdiff.mpr ⟨hy,out⟩⟩
    obtain ⟨p, hp, best⟩ := exists_max_image _ List.ofFn avail
    obtain ⟨hs, out⟩ := mem_sdiff.mp hp
    have dp : degree p = d := mem_shell.mp hs
    let S := (shell k d).filter (leLex p)
    have top : Top d S := by
      refine ⟨fun y hy => mem_shell.mp (mem_filter.mp hy).1, ?_⟩
      intro y hy z dz yz
      exact mem_filter.mpr ⟨mem_shell.mpr dz, le_trans (mem_filter.mp hy).2 yz⟩
    have subset : S ⊆ insert p L := by
      intro y hy
      obtain ⟨dy, py⟩ := mem_filter.mp hy
      by_cases mem : y ∈ L
      · exact mem_insert_of_mem mem
      · have yp := best y (mem_sdiff.mpr ⟨dy,mem⟩)
        exact mem_insert.mpr (Or.inl (List.ofFn_inj.mp (le_antisymm yp py)))
    have small : S.card ≤ (insert x F).card := by
      have bound := card_le_card subset
      rw [card_insert_of_not_mem out] at bound
      rw [card_insert_of_not_mem fresh]; omega
    have next : Homogeneous (d+1) (upper (insert x F)) := by
      intro y hy
      obtain ⟨z,hz,i,rfl⟩ := mem_upper.mp hy
      rw [deg_bump, hF _ hz]
    have safe : Avoids (upper (insert x F)) xs := by
      intro y hy z hz yz
      obtain ⟨v, hv, i, rfl⟩ := mem_upper.mp hy
      have vz : ∀ j, v j ≤ z j := fun j => (Nat.le_add_right _ _).trans (yz j)
      rcases mem_insert.mp hv with rfl | hv
      · exact xbad z hz vz
      · exact avoid _ hv z (List.mem_cons_of_mem x hz) vz
    obtain ⟨ys, gy, pw, len, guard⟩ := ih gtail badtail _ _ next
      (h _ _ hF top small) safe
    have less (z) (hz : z ∈ ys) : List.ofFn z < List.ofFn p := by
      obtain ⟨y, dy, free, zy⟩ := guard z hz
      apply lt_of_le_of_lt zy
      apply lt_of_not_ge
      intro py
      obtain ⟨v, i, eq, pv⟩ := parent (show degree y = degree p + 1 by omega) py
      have dv : degree v = d := by rw [← eq, deg_bump] at dy; omega
      exact free (mem_upper.mpr ⟨v,mem_filter.mpr ⟨mem_shell.mpr dv,pv⟩,i,eq⟩)
    refine ⟨p :: ys, ⟨dp,gy⟩, List.pairwise_cons.mpr ⟨less,pw⟩, by simp [len], ?_⟩
    intro z hz
    refine ⟨p,dp,out,?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact le_refl _
    · exact (less z hz).le

/-- Any homogeneous bad sequence admits a lexicographically decreasing
sequence of the same degrees and length if Macaulay comparison holds. -/
theorem compare {k d : ℕ} (h : Macaulay k) {xs : List (Exps k)}
    (g : Graded d xs) (bad : xs.Pairwise (fun x y => ¬ ∀ i, x i ≤ y i)) :
    ∃ ys : List (Exps k), Graded d ys ∧
      ys.Pairwise (fun x y => List.ofFn y < List.ofFn x) ∧ ys.length = xs.length := by
  obtain ⟨ys,gy,pw,len,_⟩ := dominate h g bad ∅ ∅ (by simp [Homogeneous])
    (le_refl _) (by simp [Avoids])
  exact ⟨ys,gy,pw,len⟩

#print axioms compare
end GeneralLex
