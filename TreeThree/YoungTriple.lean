import TreeThree.YoungLines

/-! From total five, three sorted parts occupy at most fifteen lines.
If the first triple is positive the prefix before the first zero is
short, which bounds the middle coordinates even on the zero layer. -/
namespace TreeThree.Young
open TreeResearch
open GlobalExchange (splitAt splitLegal)

namespace View

variable {xs : List Part} {p q u : Part}

theorem order (v : View) (p : Part) : v p 2 ≤ v p 1 ∧ v p 1 ≤ v p 0 :=
  ⟨v.down p (by decide),v.down p (by decide)⟩

private def offset (i : Nat) :=
  if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 3 else if i = 3 then 6 else 10

private theorem fits {a b : Nat} (small : b < 5) (le : a ≤ b) : offset b + a < 15 := by
  unfold offset
  repeat' first | split | omega

private theorem unique {a b c d : Nat} (small : b < 5) (few : d < 5) (one : a ≤ b)
    (two : c ≤ d) (eq : offset b + a = offset d + c) : a = c ∧ b = d := by
  unfold offset at eq
  repeat' first | split at eq | omega

private theorem zero (v : View) (ok : Play 5 (p::xs))
    (short : ∀ q ∈ p::xs, v q 3 = 0) (z : v p 2 = 0) : (p::xs).length ≤ 196602 := by
  have le (q) (h : q ∈ p::xs) : v q 1 < 5 := by
    have fit := (v.price p).trans ok.1
    have a := v.order p
    rcases List.mem_cons.mp h with rfl|m
    · omega
    have := v.order q
    by_contra! big
    exact ok.2.1 _ m (v.three (short p (.head _)) (by omega) (by omega) (by omega))
  refine chart ok (fun q => offset (v q 1) + v q 2) (fun q => v q 0) ?_ ?_
  · exact fun q h => ⟨fits (le q h) (v.order q).1,v.first q⟩
  intro q h u m eq cmp
  have same := unique (le q h) (le u m) (v.order q).1 (v.order u).1 eq
  exact v.three (short q h) cmp same.2.le same.1.le

private def total (v : View) (q : Part) := v q 0 + v q 1 + v q 2

private theorem positivePrefix (v : View) (ok : Play 5 (p::xs))
    (short : ∀ q ∈ p::xs, v q 3 = 0) (pos : 0 < v p 2)
    {pre post : List Part} (eq : xs = pre++post) (pure : ∀ q∈pre, v q 2 ≠ 0) :
    pre.length ≤ 4 := by
  subst xs
  have first := (v.price p).trans ok.1
  have init := v.order p
  have clip (q) (m : q ∈ pre) : v p 0 > v q 0 ∨ v p 1 > v q 1 ∨ v p 2 > v q 2 := by
    by_contra! bad
    exact ok.2.1 q (List.mem_append_left _ m)
      (v.three (short _ (.head _)) bad.1 bad.2.1 bad.2.2)
  refine firstLine (k:=3) (fun q => total v q - 3) (splitLegal ok.2.2).1 ?_ ?_
  · intro q h
    have := v.order q
    have := pure q h
    have := v.price q
    dsimp only [total]
    omega
  intro q m u n e
  have a := v.order q
  have b := v.order u
  have := pure q m
  have := pure u n
  have := clip q m
  have := clip u n
  dsimp only [total] at e
  apply v.three (short _ (.tail _ (List.mem_append_left _ m))) <;> omega

private theorem positive (v : View) (ok : Play 5 (p::xs))
    (short : ∀ q ∈ p::xs, v q 3 = 0) (pos : 0 < v p 2) : (p::xs).length ≤ 196602 := by
  have limit (q) (m : q ∈ p::xs) : v q 1 < 10 ∧ (0 < v q 2 → v q 1 ≤ 2) := by
    have init := (v.price p).trans ok.1
    have := v.order p
    rcases List.mem_cons.mp m with rfl|h
    · omega
    have a := v.order q
    by_cases has : v q 2 = 0
    · obtain ⟨pre,tail,rfl,before,next⟩ := splitAt (fun U => v U 2 = 0) xs
      have hi := v.positivePrefix ok short pos rfl before
      have late := (List.mem_append.mp h).resolve_left (fun g => before _ g has)
      rcases next with rfl|⟨u,rest,rfl,z⟩
      · contradiction
      have leg := (splitLegal ok.2.2).2.1
      have fit := (v.price u).trans leg.1
      have b := v.order u
      rcases List.mem_cons.mp late with rfl|l
      · omega
      have small : v q 1 < 10 := by
        by_contra! big
        exact leg.2.1 _ l (v.three (short u (.tail _ (List.mem_append_right _ (.head _))))
          (by omega) (by omega) (by omega))
      omega
    have small : v q 1 ≤ 2 := by
      by_contra! big
      exact ok.2.1 _ h (v.three (short p (.head _)) (by omega) (by omega) (by omega))
    omega
  refine chart ok (fun q => if v q 2 = 0 then v q 1 else 8+v q 1+v q 2) (fun q => v q 0)
    ?_ ?_
  · intro q m
    have := v.order q
    have := limit q m
    refine ⟨?_,v.first q⟩
    dsimp only
    split <;> omega
  intro q m u l eq le
  have h := limit q m
  have g := limit u l
  have a := v.order q
  have b := v.order u
  dsimp only at eq
  apply v.three (short q m) le <;> split at eq <;> split at eq <;> omega

theorem triple (v : View) (ok : Play 5 xs) (short : ∀ p ∈ xs, v p 3 = 0) :
    xs.length ≤ 196602 := by
  cases xs with
  | nil => decide
  | cons p xs =>
    by_cases z : v p 2 = 0
    · exact v.zero ok short z
    exact v.positive ok short (by omega)

#print axioms triple
end View
end TreeThree.Young
