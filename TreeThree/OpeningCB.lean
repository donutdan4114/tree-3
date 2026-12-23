import TreeThree.OpeningMark
import TreeThree.OpeningCBPaint

/-! Transfer from opening C into opening B. The two preliminary moves
011 and 01 each require a nonterminal zero. In all subsequent codes
the only zeros are two new leaves attached to the original mark. -/
namespace TreeThree.OpeningCB
open TreeResearch GlobalExchange Small Pairs Opening OpeningMark Alphabet

/-- Kernel checks for a preliminary play. Each member lies in B and
contains 01, hence it cannot enter an all-terminal marking. -/
def test : Nat → List Bi → Bool
  | _,[] => true
  | t,x::xs => decide (x.n ≤ t) && Small.marked x && !fits B.1 x &&
    !fits B.2 x && fits (edge 0 1) x && xs.all (fun y => !fits x y) && test (t+1) xs

private theorem checked {front : List Bi} {t : Nat} (h : test t front = true) :
    TreeLegal t front ∧ ∀ x ∈ front, after hit B x ∧ E (edge 0 1) x := by
  induction front generalizing t with
  | nil => exact ⟨trivial,by simp⟩
  | cons x xs ih =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq,marked_iff, Bool.not_eq_true',
      Bool.eq_false_iff,ne_eq,fits_iff,List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨size,tag⟩,left⟩,right⟩,zero⟩,bad⟩,rest⟩ := h
    obtain ⟨good,all⟩ := ih rest
    refine ⟨⟨size,bad,good⟩,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|g
    · exact ⟨⟨tag,left,right⟩,zero⟩
    · exact all y g

private theorem avoids {T : Bi} {m : Nat} {z : V T} :
    ¬ E (edge 0 1) (paint T z m) := by
  intro h
  obtain ⟨_,_,hx,_,a⟩ := edge_iff.mp h
  exact terminal hx a

private theorem good {T : Bi} {m : Nat} {z : V T} (pos : 0 < m) :
    after hit B (paint T z m) := by
  refine ⟨marked T z pos,?_,?_⟩
  · intro h
    obtain ⟨_,_,hx,_,a⟩ := edge_iff.mp h
    exact terminal hx a
  · intro h
    obtain ⟨_,_,_,_,hy,_,_,b⟩ := path_iff.mp h
    exact terminal hy b

private theorem lifted {p : Pair} {d t : Nat}
    (place : ∀ T : Bi, V T) (copies : Bi → Nat)
    (reflect : ∀ {S T}, after hit p S → after hit p T →
      E (paint S (place S) (copies S)) (paint T (place T) (copies T)) → E S T)
    (size : ∀ T, after hit p T → copies T ≤ d)
    {xs : List Bi} (ok : TreeLegal t xs) (all : ∀ T ∈ xs, after hit p T) :
    TreeLegal (t+d) (xs.map (fun T => paint T (place T) (copies T))) := by
  induction xs generalizing t with
  | nil => trivial
  | cons T xs ih =>
    have first := all T (.head _)
    have tail : ∀ S ∈ xs, after hit p S := fun S h => all S (.tail _ h)
    refine ⟨Nat.add_le_add ok.1 (size T first),?_,?_⟩
    · intro U hu cmp
      obtain ⟨S,hs,rfl⟩ := List.mem_map.mp hu
      exact ok.2.1 S hs (reflect first (tail S hs) cmp)
    · rw [show t+d+1=t+1+d by omega]
      exact ih ok.2.2 tail

/-- Reusable transfer with a variable number of leaves. -/
theorem intoB {p : Pair} (front : List Bi) (verify : test 4 front = true)
    (place : ∀ T : Bi, V T) (copies : Bi → Nat)
    (size : ∀ T, after hit p T → 0 < copies T ∧ copies T ≤ front.length)
    (reflect : ∀ {S T}, after hit p S → after hit p T →
      E (paint S (place S) (copies S)) (paint T (place T) (copies T)) → E S T) :
    front.length + score hit p ≤ score hit B := by
  obtain ⟨pre,before⟩ := checked verify
  obtain ⟨xs,ok,all,len⟩ := (peakSpec 4 (after hit p)).1
  have next := lifted place copies reflect (fun T ht => (size T ht).2) ok all
  have full := DecimalExchange.join pre next (by
    intro S hs T ht
    obtain ⟨U,_,rfl⟩ := List.mem_map.mp ht
    rintro ⟨e⟩
    obtain ⟨f⟩ := (before S hs).2
    exact avoids ⟨e.comp f⟩)
  have cap := (peakSpec 4 (after hit B)).2 _ full (by
    intro T ht
    rcases List.mem_append.mp ht with a|b
    · exact (before _ a).1
    obtain ⟨U,hu,rfl⟩ := List.mem_map.mp b
    exact good (size U (all U hu)).1)
  rw [List.length_append,List.length_map,len] at cap
  exact cap

theorem transfer : 2 + score hit C ≤ score hit B := by
  classical
  have chosen (T : Bi) : ∃ z, after hit C T → ∀ x, T.colour x = 0 ↔ x = z := by
    by_cases h : after hit C T
    · obtain ⟨z,hz⟩ := unique_iff.mp h
      exact ⟨z,fun _ => hz⟩
    · exact ⟨⟨0,T.nonempty⟩,fun g => (h g).elim⟩
  let loc (T : Bi) := (chosen T).choose
  refine intoB (p:=C) [path 0 1 1, edge 0 1] (by decide +kernel) loc (fun _ => 2)
    (fun _ _ => by change 0 < 2 ∧ 2 ≤ 2; decide) ?_
  intro S T hs ht cmp
  obtain ⟨f,eq⟩ := readBack (by decide : 2 ≤ 2) cmp
  refine ⟨⟨f.f,f.inj,?_,f.infimum⟩⟩
  intro x
  apply sameBit (c:=0)
  rw [(chosen T).choose_spec ht,(chosen S).choose_spec hs]
  change f.f x = loc T ↔ x = loc S
  rw [←eq]
  exact ⟨f.inj,congrArg _⟩

#print axioms intoB
#print axioms transfer
end TreeThree.OpeningCB
