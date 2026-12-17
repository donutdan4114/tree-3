import TreeThree.Interleave
import TreeThree.TwoTags

/-! Three classes survive an opening in the penultimate layer at an odd
turn. Either low class compares with the high class as well as itself. -/
namespace TreeThree.OddBudget
open TreeResearch Classes Clocks

def rel (x y : Cell) :=
  (x.id = y.id ∨ x.id < 2 ∧ y.id = 2) ∧ CombReplay.fits x.vec y.vec

def bill (m : Nat) (x : Cell) :=
  if x.id = 2 then cost x + (2*m+3) else cost x

private theorem high {m n : Nat} {xs : List Cell}
    (play : Legal rel (bill m) (n+(2*m+3)) xs) (tags : ∀ x ∈ xs, x.id=2) :
    Legal CombReplay.fits List.sum n (xs.map Cell.vec) := by
  induction xs generalizing n with
  | nil => trivial
  | cons x xs ih =>
    have eq := tags x (.head _)
    obtain ⟨fee,bad,ok⟩ := play
    rw [show n+(2*m+3)+1=n+1+(2*m+3) by omega] at ok
    refine ⟨?_,?_,ih ok (fun y hy => tags y (.tail _ hy))⟩
    · simp only [bill,eq,if_true,cost] at fee
      omega
    · intro v hv h
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
      exact bad y hy ⟨Or.inl (eq.trans (tags y (.tail _ hy)).symm),h⟩

private theorem plain {m t : Nat} {xs : List Cell} (ok : Legal rel (bill m) t xs) :
    play t xs := by
  induction xs generalizing t with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨Nat.le_trans ?_ ok.1,
      (fun y hy h => ok.2.1 y hy ⟨Or.inl h.1,h.2⟩), ih ok.2.2⟩
    unfold bill
    split <;> omega

theorem bound {m : Nat} {xs : List Cell} (hm : 64 ≤ m)
    (ok : Legal rel (bill m) (2*m+4) xs) (range : fitsRoom m 3 0 xs) :
    2*m+4+xs.length < Layers.step m (2*m+4) := by
  obtain ⟨pre,tail,rfl,only,kind⟩ := GlobalExchange.splitAt (fun x => x.id < 2) xs
  have full (x) (hx : x ∈ pre++tail) : x.vec.length=m ∧ x.id < 3 := by
    rcases range x hx with h|h <;> omega
  obtain ⟨front,rest,_⟩ := GlobalExchange.splitLegal ok
  have tags : ∀ x ∈ pre, x.id = 2 := by
    intro x hx
    have := full x (List.mem_append_left _ hx)
    have := only x hx
    omega
  have dim : ∀ a ∈ pre.map Cell.vec, a.length=m := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact (full x (List.mem_append_left _ hx)).1
  rw [show 2*m+4 = 1+(2*m+3) by omega] at front
  have start := oddStart dim (high front tags)
  rw [List.length_map] at start
  let j := 2*m+4+pre.length
  have cap := oddFinish hm start
  apply Nat.lt_of_le_of_lt _ cap
  have pos : 1 ≤ j := by unfold j; omega
  rcases kind with rfl|⟨x,ys,rfl,low⟩
  · rw [List.append_nil]
    apply Nat.le_trans _ (iter_grow _ _ _)
    exact (show j ≤ j+2 by omega).trans
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by decide) (by omega))
        (by change 0 < 2*j; omega)))
  · have plainOk : play j (x::ys) := plain rest
    have d := (full x (List.mem_append_right _ (.head _))).1
    obtain ⟨zs,good,room,len⟩ := TwoTags.ending d low plainOk.1 plainOk.2.2
      (fun a ha => range a (List.mem_append_right _ (.tail _ ha))) (by
        intro y hy test cmp
        exact rest.2.1 y hy ⟨test.imp Eq.symm (fun eq => ⟨low,eq⟩),cmp⟩)
    have limit := Interleave.bound (by omega : 2 ≤ m) (by omega : 1 ≤ 2*j)
      (by omega) (by omega) (Nat.le_refl _) good room
    rw [List.length_append,List.length_cons]
    change _ ≤ iter m 2 (16*m*(2*j)*(j+2))
    apply Nat.le_trans _ limit
    unfold j
    omega

end TreeThree.OddBudget
