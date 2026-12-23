import TreeThree.OpeningMark

/-! A short play in one class can pay a fixed cost to transfer an
entire play from another. Check only the finite prefix by computation. -/
namespace TreeThree.OpeningOffset
open TreeResearch GlobalExchange Small Pairs Opening OpeningMark Alphabet

abbrev D : Pair := (edge 0 0,fan 0 1 1)

def test (q : Pair) : Nat → List Bi → Bool
  | _,[] => true
  | t,x::xs => decide (x.n ≤ t) && Small.marked x && !fits q.1 x &&
    !fits q.2 x && xs.all (fun y => !fits x y) && test q (t+1) xs

theorem checked {q : Pair} {front : List Bi} {t : Nat} (h : test q t front = true) :
    TreeLegal t front ∧ ∀ x ∈ front, after hit q x := by
  induction front generalizing t with
  | nil => exact ⟨trivial,by simp⟩
  | cons x xs ih =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq,marked_iff,Bool.not_eq_true',
      Bool.eq_false_iff,ne_eq,fits_iff,List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨size,tag⟩,left⟩,right⟩,bad⟩,rest⟩ := h
    obtain ⟨good,all⟩ := ih rest
    refine ⟨⟨size,bad,good⟩,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|g
    · exact ⟨tag,left,right⟩
    · exact all y g

theorem shifted {P : Game} {d t : Nat} (code : Bi → Bi)
    (size : ∀ T, P T → (code T).n ≤ T.n+d)
    (reflect : ∀ {S T}, P S → P T → E (code S) (code T) → E S T)
    {xs : List Bi} (ok : TreeLegal t xs) (all : ∀ T ∈ xs, P T) :
    TreeLegal (t+d) (xs.map code) := by
  induction xs generalizing t with
  | nil => trivial
  | cons T xs ih =>
    have first := all T (.head _)
    have tail : ∀ S ∈ xs, P S := fun S h => all S (.tail _ h)
    refine ⟨(size T first).trans (Nat.add_le_add_right ok.1 d),?_,?_⟩
    · intro U hu cmp
      obtain ⟨S,hs,rfl⟩ := List.mem_map.mp hu
      exact ok.2.1 S hs (reflect first (tail S hs) cmp)
    · rw [show t+d+1=t+1+d by omega]
      exact ih ok.2.2 tail

theorem offset {p q : Pair} (front : List Bi) (verify : test q 4 front = true)
    (code : Bi → Bi) (size : ∀ T, after hit p T → (code T).n ≤ T.n+front.length)
    (good : ∀ T, after hit p T → after hit q (code T))
    (avoid : ∀ U ∈ front, ∀ T, after hit p T → ¬ E U (code T))
    (reflect : ∀ {S T}, after hit p S → after hit p T → E (code S) (code T) → E S T) :
    front.length + score hit p ≤ score hit q := by
  obtain ⟨pre,before⟩ := checked verify
  obtain ⟨xs,ok,all,len⟩ := (peakSpec 4 (after hit p)).1
  have tail := shifted code size reflect ok all
  have full := DecimalExchange.join pre tail (by
    intro S hs T ht
    obtain ⟨U,hU,rfl⟩ := List.mem_map.mp ht
    exact avoid S hs U (all U hU))
  have cap := (peakSpec 4 (after hit q)).2 _ full (by
    intro T ht
    rcases List.mem_append.mp ht with a|b
    · exact before _ a
    obtain ⟨U,hu,rfl⟩ := List.mem_map.mp b
    exact good U (all U hu))
  rw [List.length_append,List.length_map,len] at cap
  exact cap

#print axioms offset
end TreeThree.OpeningOffset
