import TreeThree.WeakStemThree
import TreeThree.GreenStemLevels

/-! From budget three, arbitrary stem lengths and arbitrary interleavings
give exactly the same endpoint as four complete descending layers. -/
namespace TreeThree.WeakStem
open TreeResearch Sorted
open WeakCount (charge lines plane loose mapOn)
variable {t : Nat} {x : Triple} {xs : List Triple}


theorem unrestricted (us : List Triple) (h : Play 3 us) :
    3+us.length+1 ≤ 422212465065980 := by
  cases us with
  | nil => decide
  | cons x xs =>
    obtain ⟨ok,lim⟩ := rest h
    have p := h.1.1
    have q := h.2 x (.head _)
    unfold cost at p
    unfold ordered at q
    rw [List.length_cons,show 3+(xs.length+1)=4+xs.length by omega]
    rcases show x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 ∨ x.1 = 3 by omega with a|a|a|a
    · by_cases b : x.2.1 = 0
      · have cap : 4+xs.length+1 ≤ (4+1)*2^9 := by
          apply lines ok.1 (fun y => y.2.1*3 + y.2.2) Prod.fst
          · intro y m
            have := lim y m
            unfold cost
            omega
          intro y m z n eq le
          have := lim y m
          have := lim z n
          unfold below
          omega
        exact Nat.le_trans cap (by decide)
      have cap : 4+xs.length+1 ≤ loose 0 1 4 := by
        apply plane ok.1 (fun y => y.2.1 = 0) Prod.fst (fun y => y.2.2)
          (fun _ => 0) Prod.fst
        · intro y _ _
          unfold cost
          omega
        · intro y m _
          unfold cost
          omega
        · intro y m u z n v le g
          unfold below
          omega
        intro y m u z n v _ le
        have := lim y m
        have := lim z n
        unfold below
        omega
      exact Nat.le_trans cap (by decide)
    · by_cases b : x.2.1 = 0
      · have cap : 4+xs.length+1 ≤ loose 0 3 4 := by
          apply mainRows ok (fun y => y.2.1+y.2.2) Prod.fst
          · intro y m high
            have := lim y m
            unfold cost
            omega
          intro y m u z n v eq le
          have := lim y m
          have := lim z n
          unfold below
          omega
        exact Nat.le_trans cap (by decide)
      apply twoPlanes ok
      intro y m u
      have := lim y m
      omega
    · have cap := WeakLayers.four (topLine true ok (by
        intro y m high
        have := lim y m
        simp only [if_true]
        omega))
      rw [List.length_map] at cap
      omega
    apply capped xs ok
    intro y m
    have := lim y m
    omega

theorem sharp : (∃ xs, Play 3 xs ∧ xs.length = 422212465065976) ∧
    ∀ xs, Play 3 xs → xs.length ≤ 422212465065976 :=
  ⟨GreenStem.triples,fun xs h => by have := unrestricted xs h; omega⟩

#print axioms unrestricted
#print axioms sharp
end TreeThree.WeakStem
