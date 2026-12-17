import Std

namespace CombFrontier

/-- On a binary comb, matching at the root consumes the first spine letter.
    A dive skips the first target letter. -/
def native (source : List Nat) : List Nat → Bool
  | [] => source.isEmpty
  | b::v =>
    match source with
    | [] => true
    | a::u => (decide (a≤b) && native u v) || native (a::u) v

def greedy (source : List Nat) : List Nat → Bool
  | [] => source.isEmpty
  | b::v =>
    match source with
    | [] => true
    | a::u => if a≤b then greedy u v else greedy (a::u) v

theorem empty (v : List Nat) : native [] v = true := by
  cases v <;> rfl

theorem drop (a : Nat) (u v : List Nat) : native (a::u) v = true → native u v = true := by
  induction v generalizing a u with
  | nil => simp [native]
  | cons b v ih =>
    simp only [native, Bool.or_eq_true, Bool.and_eq_true]
    intro h
    cases u with
    | nil => rfl
    | cons c u =>
      simp only [Bool.or_eq_true, Bool.and_eq_true]
      right
      rcases h with ⟨_,h⟩ | h
      · exact h
      · exact ih a (c::u) h

theorem greedy_exact (u v : List Nat) : greedy u v = native u v := by
  induction v generalizing u with
  | nil => rfl
  | cons b v ih =>
    cases u with
    | nil => rfl
    | cons a u =>
      by_cases h : a≤b
      · simp only [greedy,native, h, if_true, decide_true, Bool.true_and, ih]
        cases hu : native u v with
        | true => rfl
        | false =>
          cases hs : native (a::u) v with
          | false => rfl
          | true => have := drop a u v hs; simp_all
      · simp [greedy, native, h, ih]

theorem cancel (initial u v : List Nat) :
    native (initial++u) (initial++v) = native u v := by
  simp only [←greedy_exact]
  induction initial with
  | nil => rfl
  | cons a w ih => simpa [greedy] using ih

theorem markerBudget {j g r : Nat} (fund : 64≤j) (weight : 1+2*r≤j)
    (chain : j≤g+4) : j-6+2*(max r 1+1) ≤ j+g := by omega

theorem cubeEndpoint (q : Nat) : 2^(2+q)-1 = 4*2^q-1 := by
  rw [Nat.pow_add]

theorem decimal {n : Nat} (h : n%100=36) : (4*n-1)%100=43 := by omega

#print axioms greedy_exact
#print axioms cancel
#print axioms markerBudget
#print axioms cubeEndpoint
#print axioms decimal

end CombFrontier
