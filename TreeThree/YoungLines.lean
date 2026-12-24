import TreeThree.YoungProfiles
import NativeSheets

/-! A line fixes all coordinates except one. The existing line estimate
counts even plays which freely interleave the different lines. -/
namespace TreeThree.Young
open TreeResearch
open GlobalExchange (splitAt splitLegal)
open NativeSheets (Tag Within lineBound)

variable {p q : Part} {xs : List Part} {t k : Nat}

theorem chart (ok : Play 5 xs) (line rank : Part → Nat)
    (bounds : ∀ p ∈ xs, line p < 15 ∧ rank p ≤ mass p)
    (lift : ∀ p ∈ xs, ∀ q ∈ xs, line p = line q → rank p ≤ rank q → below p q) :
    xs.length ≤ 196602 := by
  let encode (p : Part) := Tag.line (line p) (rank p)
  have replay {ys : List Part} {t : Nat} (h : Play t ys)
      (sub : ∀ p∈ys, p ∈ xs) : NativeSheets.Play t (ys.map encode) := by
    induction ys generalizing t with
    | nil => trivial
    | cons p ys ih =>
      have m := sub p (.head _)
      refine ⟨(bounds _ m).2.trans h.1,?_,ih h.2.2 (fun y a => sub _ (.tail _ a))⟩
      intro X a cmp
      obtain ⟨q,n,rfl⟩ := List.mem_map.mp a
      exact h.2.1 _ n (lift _ m _ (sub _ (.tail _ n)) cmp.1 cmp.2)
  have b := lineBound 15 5 _ (replay ok (fun _ m => m)) (by
    intro X a
    obtain ⟨p,n,rfl⟩ := List.mem_map.mp a
    exact (bounds _ n).1)
  rw [List.length_map] at b
  omega

private theorem decreasing (rank : Part → Nat) (ok : Play t xs)
    (bound : ∀ p∈xs, rank p < k)
    (lift : ∀ p∈xs, ∀ q∈xs, rank p ≤ rank q → below p q) : xs.length ≤ k := by
  induction xs generalizing t k with
  | nil => exact Nat.zero_le _
  | cons p xs ih =>
    have h := bound p (.head _)
    have a := ih (k:=rank p) ok.2.2
      (fun x m => Nat.lt_of_not_ge fun e => ok.2.1 x m (lift p (.head _) x (.tail _ m) e))
      (fun x m y n => lift x (.tail _ m) y (.tail _ n))
    rw [List.length_cons]
    omega

theorem firstLine (rank : Part → Nat) (ok : Play t xs)
    (bound : ∀ p∈xs, rank p + k ≤ mass p)
    (lift : ∀ p∈xs, ∀ q∈xs, rank p ≤ rank q → below p q) :
    xs.length ≤ t+1-k := by
  cases xs with
  | nil => exact Nat.zero_le _
  | cons p xs =>
    have h := (bound p (.head _)).trans ok.1
    apply decreasing rank ok _ lift
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · omega
    have u : rank x < rank p := Nat.lt_of_not_ge fun e =>
      ok.2.1 x m (lift p (.head _) x (.tail _ m) e)
    omega

/-- Two rows in one orientation, or a single row in a second orientation. -/
theorem pairLine (v u : View) (ok : Play 5 xs)
    (kind : ∀ p ∈ xs, v p 2 = 0 ∨ u p 1 = 0) : xs.length ≤ 196602 := by
  have single (p) (hp : u p 1 = 0) (q) (e : u p 0 ≤ u q 0) : below p q :=
    u.two ((u.down p (by decide : 1≤2)).trans_eq hp |>.antisymm (Nat.zero_le _))
      e (hp.le.trans (Nat.zero_le _))
  have small (p) (m : p ∈ xs) (h : v p 2 = 0) : v p 1 ≤ 11 := by
    obtain ⟨pre,post,rfl,before,next⟩ := splitAt (fun x => v x 2 = 0) xs
    obtain ⟨a,b,_⟩ := splitLegal ok
    have one (q) (g : q ∈ pre) : u q 1 = 0 :=
      (kind q (List.mem_append_left _ g)).resolve_left (before q g)
    have n : pre.length ≤ 6 :=
      firstLine (k:=0) (fun q => u q 0) a (fun q _ => u.first q)
        (fun q l r _ => single q (one q l) r)
    have ppost : p ∈ post := (List.mem_append.mp m).resolve_left (fun g => before p g h)
    rcases next with rfl|⟨q,tail,rfl,eq⟩
    · contradiction
    have fit := (v.first q).trans b.1
    have down := v.down q (by decide : 0≤1)
    rcases List.mem_cons.mp ppost with rfl|g
    · omega
    by_contra! big
    have := v.down p (by decide : 0≤1)
    exact b.2.1 _ g (v.two eq (by omega) (by omega))
  refine chart ok (fun p => if v p 2 = 0 then v p 1 else 14)
    (fun p => if v p 2 = 0 then v p 0 else u p 0) ?_ ?_
  · intro p h
    dsimp only
    split
    next z => exact ⟨(small p h z).trans_lt (by decide),v.first _⟩
    exact ⟨by decide,u.first _⟩
  intro p m q n eq le
  dsimp only at eq le
  by_cases a : v p 2 = 0
  · rw [if_pos a] at eq le
    by_cases b : v q 2 = 0
    · rw [if_pos b] at eq le
      exact v.two a le eq.le
    rw [if_neg b] at eq
    have := small p m a
    omega
  rw [if_neg a] at eq le
  by_cases b : v q 2 = 0
  · rw [if_pos b] at eq
    have := small q n b
    omega
  rw [if_neg b] at le
  exact single _ ((kind p m).resolve_left a) q le

theorem hookFit (thin : row p 1 ≤ 1) (a : row p 0 ≤ row q 0) (b : col p 0 ≤ col q 0) :
    below p q := by
  apply rowReflect
  intro i
  cases i with
  | zero => exact a
  | succ i =>
    have h := (rowDown p (show 1 ≤ i+1 by omega)).trans thin
    by_cases z : row p (i+1) = 0
    · omega
    exact (show row p (i+1) ≤ 1 from h).trans
      (transpose.mp ((transpose.mpr (by omega : 0 < row p (i+1))).trans_le b))

theorem hooks (ok : Play 5 xs) (thin : ∀ p ∈ xs, row p 1 ≤ 1) :
    xs.length ≤ 196602 := by
  have small (p) (m : p ∈ xs) : row p 0 ≤ 5 ∨ col p 0 ≤ 5 := by
    cases xs with
    | nil => contradiction
    | cons q xs =>
      have a : row q 0 ≤ 5 := (rows.first q).trans ok.1
      have b : col q 0 ≤ 5 := (cols.first q).trans ok.1
      rcases List.mem_cons.mp m with rfl|m
      · exact .inl a
      by_contra! big
      exact ok.2.1 _ m (hookFit (thin q (.head _)) (by omega) (by omega))
  refine chart ok (fun p => if row p 0 ≤ 5 then row p 0 else 6+col p 0)
    (fun p => if row p 0 ≤ 5 then col p 0 else row p 0) ?_ ?_
  · intro p m
    have := small p m
    dsimp only
    split
    · exact ⟨by omega,cols.first _⟩
    exact ⟨by omega,rows.first _⟩
  intro p m q n eq le
  dsimp only at eq le
  by_cases a : row p 0 ≤ 5 <;> by_cases b : row q 0 ≤ 5 <;>
    simp only [a,b,ite_true,ite_false] at eq le <;> apply hookFit (thin p m) <;> omega

#print axioms pairLine
#print axioms hooks
end TreeThree.Young
