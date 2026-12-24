import TreeThree.WeakCount
import TreeThree.WeakLayersBase

/-! The few open stem configurations reduce either to a plane with
independent lines or to the first two layers and a line of offset two. -/
namespace TreeThree.WeakStem
open TreeResearch Sorted
open WeakCount (charge lines plane loose mapOn)
variable {t : Nat} {x : Triple} {xs : List Triple}


def target := 422212465065980

/-- A move at (a,b,c) leaves two alternatives at every stem at least a. -/
theorem rest (h : Play t (x::xs)) :
    Play (t+1) xs ∧ ∀ y ∈ xs,
      y.2.1 ≤ y.2.2 ∧ (y.1 < x.1 ∨ y.2.1 < x.2.1 ∨ y.2.2 < x.2.2) := by
  refine ⟨⟨h.1.2.2,fun _ m => h.2 _ (.tail _ m)⟩,?_⟩
  intro y m
  refine ⟨h.2 _ (.tail _ m),?_⟩
  have a := h.1.2.1 y m
  unfold below at a
  omega

theorem toss {k : Nat} (h : Play t xs) (P : Triple → Prop) (idx : Triple → Nat)
    (range : ∀ y∈xs, ¬P y → idx y < k)
    (key : ∀ y∈xs, ¬P y → ∀ z∈xs, ¬P z → idx y = idx z → below y z) :
    ∃ ys, Play (t+k) ys ∧ xs.length ≤ k + ys.length ∧ ∀ y∈ys, y∈xs ∧ P y := by
  obtain ⟨ys,ok,len,m⟩ := charge h.1 P idx range key
  exact ⟨ys,⟨ok,fun _ a => h.2 _ (m _ a).1⟩,len,m⟩

/-- A root layer plus other stems on at most l independent lines. -/
theorem mainRows {l k : Nat} (ok : Play t xs) (group rank : Triple → Nat)
    (fits : ∀ y ∈ xs, 0 < y.1 → group y < l ∧ k + rank y ≤ cost y)
    (same : ∀ y ∈ xs, 0 < y.1 → ∀ z ∈ xs, 0 < z.1 →
      group y = group z → rank y ≤ rank z → below y z) :
    t+xs.length+1 ≤ loose k l t := by
  apply plane ok.1 (fun y => y.1 = 0) (fun y => y.2.1) (fun y => y.2.2) group rank
  · intro y _ e
    unfold cost
    omega
  · exact fun y m e => fits y m (Nat.pos_of_ne_zero e)
  · intro y _ a z _ b u v
    exact ⟨a.symm ▸ Nat.zero_le _,u,v⟩
  exact fun y m a z n b => same y m (Nat.pos_of_ne_zero a) z n (Nat.pos_of_ne_zero b)

/-- The extra term has stem ≥ 2, short arm zero, and a single free coordinate. -/
def pack (y : Triple) : WeakLayers.Move :=
  if y.1 ≤ 1 then .point y else .line 0 (y.1 - 2 + y.2.2)

theorem topLine (varyStem : Bool) (ok : Play t xs)
    (lim : ∀ y ∈ xs, 2 ≤ y.1 → y.2.1 = 0 ∧ (if varyStem then y.2.2 = 0 else y.1 = 2)) :
    WeakLayers.Play t 1 (xs.map pack) := by
  refine ⟨mapOn ok.1 pack ?_ ?_,?_⟩
  · intro y _
    unfold pack
    split
    · exact Nat.le_refl _
    change 2 + (y.1 - 2 + y.2.2) ≤ y.1 + y.2.1 + y.2.2
    omega
  · intro y m z n e
    unfold pack at e
    split at e <;> split at e
    · exact e
    · contradiction
    · contradiction
    have f := lim y m (by omega)
    have g := lim z n (by omega)
    change (0:Nat)=0 ∧ y.1-2+y.2.2 ≤ z.1-2+z.2.2 at e
    unfold below
    cases varyStem <;> simp at f g <;> omega
  intro x m
  obtain ⟨y,b,rfl⟩ := List.mem_map.mp m
  unfold pack
  split
  next h => exact ⟨ok.2 _ b,h⟩
  exact Nat.zero_lt_one

/-- After a root-layer move of weight at most four, at most three
residual root terms have short arm ≥ 2, namely (2,2), (2,3), (3,3). -/
theorem rootThree (ok : Play 5 xs)
    (lim : ∀ y∈xs, (0 < y.1 → y.2.1 = 0) ∧ (y.1 = 0 → 2 ≤ y.2.1 → y.2.2 < 4)) :
    5+xs.length+1 ≤ target := by
  obtain ⟨ys,good,len,m⟩ := toss (k:=3) ok (fun y => y.2.1 < 2)
    (fun y => y.2.1+y.2.2-4) (by
      intro y u h
      have := lim y u
      have a := ok.2 y u
      unfold ordered at a
      dsimp only
      omega) (by
      intro y u h z v g eq
      have := lim y u
      have := lim z v
      have a := ok.2 y u
      have b := ok.2 z v
      unfold ordered at a b
      dsimp only at eq
      unfold below
      omega)
  have cap : 8 + ys.length + 1 ≤ loose 0 2 8 := by
    apply plane good.1 (fun y => 0 < y.1) Prod.fst (fun y => y.2.2)
      (fun y => y.2.1) (fun y => y.2.2)
    · intro y _ _
      unfold cost
      omega
    · intro y u _
      exact ⟨(m y u).2,by unfold cost; omega⟩
    · intro y u a z v b le hi
      exact ⟨le,Nat.le_of_eq (((lim y (m y u).1).1 a).trans
        ((lim z (m z v).1).1 b).symm),hi⟩
    intro y u a z v b eq le
    unfold below
    omega
  exact Nat.le_trans (by omega : 5+xs.length+1 ≤ 8+ys.length+1)
    (Nat.le_trans cap (by decide))

theorem twoPlanes (ok : Play 4 xs) (lim : ∀ y∈xs, 0 < y.1 → y.2.1 = 0) :
    4+xs.length+1 ≤ target := by
  cases xs with
  | nil => decide
  | cons x xs =>
    obtain ⟨tail,small⟩ := rest ok
    have price := ok.1.1
    have ord := ok.2 x (.head _)
    unfold cost at price
    unfold ordered at ord
    rw [List.length_cons,show 4+(xs.length+1)=5+xs.length by omega]
    by_cases a : x.1 = 0
    · apply rootThree tail
      intro y m
      have := small y m
      exact ⟨lim y (.tail _ m),by omega⟩
    have z := lim x (.head _) (Nat.pos_of_ne_zero a)
    let label (y : Triple) := if y.1 < x.1 then y.1-1 else x.1-1+y.2.2
    let rank (y : Triple) := if y.1 < x.1 then y.2.2 else y.1-1
    have cap : 5+xs.length+1 ≤ loose 1 3 5 := by
      apply mainRows tail label rank
      · intro y m h
        have := small y m
        unfold label rank cost
        split <;> omega
      intro y m u v n b eq le
      have := lim y (.tail _ m) u
      have := lim v (.tail _ n) b
      unfold below
      by_cases f : y.1 < x.1 <;> by_cases g : v.1 < x.1 <;>
        simp [label,rank,f,g] at eq le <;> omega
    exact Nat.le_trans cap (by decide)

end TreeThree.WeakStem
