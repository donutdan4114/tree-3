import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
One nonnegative score and one exponent per choice. The factor product records
all choices with multiplicity. If each digit can hold the total multiplicity,
the largest occupied score in a specified block can be read by division,
remainder, and a binary logarithm. The expansion below is only used in the proof.
-/

namespace TreeThree.DigitProduct

/-- An entry is a pair (score, exponent). -/
def product (fs : List (List (Nat × Nat))) (w L : Nat) : Nat :=
  (fs.map fun f => (f.map fun p => 2^(w*p.1 + L*p.2)).sum).prod

/-- Select one entry from each factor and sum the two coordinates separately. -/
def Achieves : List (List (Nat × Nat)) → Nat → Nat → Prop
  | [], s, e => s = 0 ∧ e = 0
  | f::fs, s, e => ∃ p ∈ f, ∃ s' e', Achieves fs s' e' ∧ s = p.1 + s' ∧ e = p.2 + e'

private def plus (p q : Nat × Nat) := (p.1 + q.1, p.2 + q.2)
private def mon (w L : Nat) (p : Nat × Nat) : Nat := 2^(w*p.1 + L*p.2)

private def terms : List (List (Nat × Nat)) → List (Nat × Nat)
  | [] => [(0, 0)]
  | f::fs => f.flatMap fun p => (terms fs).map (plus p)

private theorem mem_terms (fs : List (List (Nat × Nat))) (s e : Nat) :
    (s,e) ∈ terms fs ↔ Achieves fs s e := by
  induction fs generalizing s e with
  | nil => simp [terms, Achieves]
  | cons f fs ih =>
    rw [terms, List.mem_flatMap, Achieves]
    constructor
    · rintro ⟨p, hp, hm⟩
      obtain ⟨⟨t, b⟩, ht, eq⟩ := List.mem_map.mp hm
      exact ⟨p, hp, t, b, (ih t b).mp ht,
        congrArg Prod.fst eq.symm, congrArg Prod.snd eq.symm⟩
    · rintro ⟨p, hp, t, b, ht, rfl, rfl⟩
      exact ⟨p, hp, List.mem_map.mpr ⟨(t,b), (ih t b).mpr ht, rfl⟩⟩

private theorem length_terms (fs : List (List (Nat × Nat))) :
    (terms fs).length = (fs.map List.length).prod := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [terms, List.map_cons, List.prod_cons, ← ih]
    induction f with
    | nil => simp
    | cons p f hf =>
      rw [List.flatMap_cons, List.length_append, List.length_map, hf, List.length_cons,
        Nat.succ_mul, Nat.add_comm]

private theorem expand_row (w L : Nat) (p : Nat × Nat) (xs : List (Nat × Nat)) :
    ((xs.map (plus p)).map (mon w L)).sum = mon w L p * (xs.map (mon w L)).sum := by
  induction xs with
  | nil => simp
  | cons q xs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons,
      Nat.mul_add]
    apply congrArg (· + _)
    simp only [mon, plus, Nat.mul_add, ← Nat.pow_add]
    congr 1
    omega

private theorem expand (fs : List (List (Nat × Nat))) (w L : Nat) :
    product fs w L = ((terms fs).map (mon w L)).sum := by
  induction fs with
  | nil => simp [product, terms, mon]
  | cons f fs ih =>
    change (f.map (mon w L)).sum * product fs w L = _
    rw [ih, terms]
    induction f with
    | nil => simp
    | cons p f hf =>
      rw [List.map_cons, List.sum_cons, Nat.add_mul, hf, List.flatMap_cons,
        List.map_append, List.sum_append, expand_row]

private def low (w L a : Nat) (p : Nat × Nat) :=
  if p.2 < a then mon w L p else 0

private def digit (w a : Nat) (p : Nat × Nat) : Nat :=
  if p.2 = a then 2^(w*p.1) else 0

private theorem split_one (w L a : Nat) (p : Nat × Nat) :
    ∃ h : Nat, mon w L p = low w L a p + 2^(L*a) * (digit w a p + 2^L * h) := by
  unfold low digit mon
  by_cases lt : p.2 < a
  · exact ⟨0, by simp [lt, Nat.ne_of_lt lt]⟩
  by_cases eq : p.2 = a
  · refine ⟨0, ?_⟩
    rw [if_neg lt, if_pos eq]
    simp only [eq, Nat.mul_zero, Nat.add_zero, Nat.zero_add,
      ← Nat.pow_add]
    rw [Nat.add_comm]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show a+1 ≤ p.2 by omega)
    refine ⟨2^(w*p.1 + L*d), ?_⟩
    rw [if_neg lt, if_neg eq]
    simp only [Nat.zero_add, ← Nat.pow_add, hd, Nat.mul_add,
      Nat.mul_one]
    congr 1
    omega

private theorem split_terms (w L a : Nat) (xs : List (Nat × Nat)) :
    ∃ h : Nat, (xs.map (mon w L)).sum =
      (xs.map (low w L a)).sum + 2^(L*a) * ((xs.map (digit w a)).sum + 2^L * h) := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons p xs ih =>
    obtain ⟨i, hi⟩ := split_one w L a p
    obtain ⟨j, hj⟩ := ih
    refine ⟨i+j, ?_⟩
    simp only [List.map_cons, List.sum_cons, hi, hj, Nat.mul_add]
    omega

private theorem small_sum (xs : List (Nat × Nat)) (f : Nat × Nat → Nat) (w b : Nat)
    (count : xs.length < 2^w) (each : ∀ p ∈ xs, f p ≤ 2^b) :
    (xs.map f).sum < 2^(w+b) := by
  rw [Nat.pow_add]
  apply Nat.lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right count (Nat.pow_pos (by decide)))
  clear count
  induction xs with
  | nil => simp
  | cons p xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm _ (2^b)]
    exact Nat.add_le_add (each p (by simp)) (ih fun q hq => each q (List.mem_cons_of_mem _ hq))

private theorem low_bound (xs : List (Nat × Nat)) (w L N a : Nat)
    (cap : ∀ p ∈ xs, p.1 ≤ N) (count : xs.length < 2^w) (width : L = w*(N+1)) :
    (xs.map (low w L a)).sum < 2^(L*a) := by
  cases a with
  | zero =>
    induction xs with
    | nil => simp
    | cons p xs ih =>
      simp only [List.map_cons, List.sum_cons, low, Nat.not_lt_zero, if_false, Nat.zero_add]
      exact ih (fun q hq => cap q (List.mem_cons_of_mem _ hq))
        (Nat.lt_trans (by simp) count)
  | succ b =>
    have h : L*(b+1) = w+(w*N+L*b) := by
      rw [Nat.mul_succ]
      have : L = w*N+w := by rw [width, Nat.mul_succ]
      omega
    rw [h]
    apply small_sum _ _ _ _ count
    intro p hp
    unfold low
    split
    · rename_i lt
      exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add
        (Nat.mul_le_mul_left w (cap p hp)) (Nat.mul_le_mul_left L (by omega)))
    · exact Nat.zero_le _

private theorem digit_bound (xs : List (Nat × Nat)) (w k a : Nat)
    (count : xs.length < 2^w) (best : ∀ p ∈ xs, p.2 = a → p.1 ≤ k) :
    (xs.map (digit w a)).sum < 2^(w*(k+1)) := by
  rw [Nat.mul_succ, Nat.add_comm]
  apply small_sum _ _ _ _ count
  intro p hp
  unfold digit
  split
  · rename_i eq
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w (best p hp eq))
  · exact Nat.zero_le _

private theorem digit_lower (xs : List (Nat × Nat)) (w k a : Nat) (hit : (k,a) ∈ xs) :
    2^(w*k) ≤ (xs.map (digit w a)).sum := by
  induction xs with
  | nil => simp at hit
  | cons p xs ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hit with rfl | mem
    · simp [digit]
    · exact Nat.le_trans (ih mem) (Nat.le_add_left _ _)

/-- No coefficient can carry to the next score. The block at exponent
`a` therefore reveals the greatest achieved score `k` at that exponent. -/
theorem extract {fs : List (List (Nat × Nat))} {w L N k a : Nat}
    (cap : ∀ s e, Achieves fs s e → s ≤ N)
    (count : (fs.map List.length).prod < 2^w)
    (width : L = w*(N+1)) (pos : 0 < w)
    (hit : Achieves fs k a) (best : ∀ s, Achieves fs s a → s ≤ k) :
    k = Nat.log2 ((product fs w L / 2^(L*a)) % 2^L) / w := by
  rw [← length_terms] at count
  have bound : ∀ p ∈ terms fs, p.1 ≤ N := fun p hp =>
    cap _ _ ((mem_terms fs p.1 p.2).mp hp)
  have best' : ∀ p ∈ terms fs, p.2 = a → p.1 ≤ k := by
    rintro ⟨s,e⟩ hs he
    change e = a at he
    subst e
    exact best s ((mem_terms fs s a).mp hs)
  obtain ⟨h, hh⟩ := split_terms w L a (terms fs)
  have lo := low_bound _ w L N a bound count width
  have hi := digit_bound _ w k a count best'
  have le := digit_lower _ w k a ((mem_terms fs k a).mpr hit)
  have fits : ((terms fs).map (digit w a)).sum < 2^L := by
    rw [width]
    exact Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left w (Nat.succ_le_succ (cap _ _ hit))))
  rw [expand, hh, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt lo,
    Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt fits]
  have nz := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) le)
  apply Nat.le_antisymm
  · rw [Nat.le_div_iff_mul_le pos, Nat.mul_comm]
    exact (Nat.le_log2 nz).mpr le
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul pos, Nat.mul_comm]
    exact (Nat.log2_lt nz).mpr hi

end TreeThree.DigitProduct
