import TreeThree.WeakStemBase
import TreeThree.WeakLayers

/-! Exact small stem games. The inequalities deliberately allow
slack except on the branch feeding the next two stem layers. -/
namespace TreeThree.WeakStem
open TreeResearch Sorted
open WeakCount (charge lines plane loose mapOn)
variable {t : Nat} {x : Triple} {xs : List Triple}


theorem middle (ok : Play 5 xs) (bound : ∀ y∈xs, y.1 ≤ 2)
    (kind : (∀ y∈xs, 0 < y.1 → y.2.2 < 3) ∨
      (∀ y∈xs, 0 < y.1 → 0 < y.2.1 → y.2.2 < 2)) :
    5+xs.length+1 ≤ target := by
  rcases kind with few|thin
  · obtain ⟨ys,h,len,m⟩ := toss (k:=18) ok (fun y => y.1 = 0)
      (fun y => (y.1-1)*9+y.2.1*3+y.2.2) (by
        intro y u a
        have := bound y u
        have := few y u (Nat.pos_of_ne_zero a)
        have h := ok.2 y u
        unfold ordered at h
        dsimp only
        omega) (by
        intro y u a z v b eq
        have := bound y u
        have := bound z v
        have := few y u (Nat.pos_of_ne_zero a)
        have := few z v (Nat.pos_of_ne_zero b)
        have h := ok.2 y u
        have g := ok.2 z v
        unfold ordered at h g
        dsimp only at eq
        unfold below
        omega)
    have cap := mainRows (l:=0) (k:=0) h (fun _ => 0) (fun _ => 0)
      (fun y u a => False.elim (Nat.ne_of_gt a (m y u).2))
      (fun y u a => False.elim (Nat.ne_of_gt a (m y u).2))
    have le : loose 0 0 (5+18) ≤ target := by decide
    omega
  obtain ⟨ys,h,len,m⟩ := toss (k:=2) ok (fun y => y.1 = 0 ∨ y.2.1 = 0)
    (fun y => y.1-1) (by
      intro y u a
      have := bound y u
      dsimp only
      omega) (by
      intro y u a z v b eq
      have := thin y u
      have := thin z v
      have h := ok.2 y u
      have g := ok.2 z v
      unfold ordered at h g
      dsimp only at eq
      unfold below
      omega)
  have cap : 7+ys.length+1 ≤ loose 0 2 7 := by
    apply mainRows h (fun y => y.1-1) (fun y => y.2.2)
    · intro y u a
      have := bound y (m y u).1
      unfold cost
      omega
    intro y u a z v b eq le
    have := (m y u).2
    have := (m z v).2
    unfold below
    omega
  have le : loose 0 2 7 ≤ target := by decide
  omega

theorem capped (us : List Triple) (h : Play 4 us) (short : ∀ y∈us, y.1 ≤ 2) :
    4+us.length+1 ≤ 422212465065980 := by
  cases us with
  | nil => decide
  | cons x xs =>
    obtain ⟨ok,lim⟩ := rest h
    have bound : ∀ y∈xs, y.1 ≤ 2 := fun y m => short y (.tail _ m)
    have a := short x (.head _)
    have b := h.1.1
    have c := h.2 x (.head _)
    unfold cost at b
    unfold ordered at c
    rw [List.length_cons,show 4+(xs.length+1)=5+xs.length by omega]
    change 5+xs.length+1 ≤ target
    rcases show x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 by omega with e|e|e
    · have cap : 5+xs.length+1 ≤ (5+1)*2^12 := by
        apply lines ok.1 (fun y => y.1*4+y.2.1) (fun y => y.2.2)
        · intro y m
          have := bound y m
          have := lim y m
          unfold cost
          omega
        intro y m z n eq le
        have := lim y m
        have := lim z n
        unfold below
        omega
      exact Nat.le_trans cap (by decide)
    · apply middle ok bound
      by_cases z : x.2.1 = 0
      · left
        intro y m u
        have := lim y m
        omega
      right
      intro y m u v
      have := lim y m
      omega
    by_cases z : x.2.1 = 0
    · obtain ⟨ys,good,len,mem⟩ := toss (k:=3) ok (fun y => y.1 ≤ 1)
        (fun y => y.2.1+y.2.2) (by
          intro y m high
          have := lim y m
          dsimp only
          omega) (by
          intro y m high v n high' eq
          have := bound y m
          have := bound v n
          have := lim y m
          have := lim v n
          dsimp only at eq
          unfold below
          omega)
      have cap := WeakLayers.eightPlain good (fun _ m => (mem _ m).2)
      unfold target
      omega
    have cap := WeakLayers.five (topLine false ok (by
      intro y m high
      have := lim y m
      have := bound y m
      simp only [Bool.false_eq_true,if_false]
      omega))
    rw [List.length_map] at cap
    exact cap

#print axioms capped
end TreeThree.WeakStem
