import TreeThree.Core
import FourShadow
import StableCompression

/-!
Reverse stars and bars in any positive number of variables. With k+1
variables the largest bar is k-1 plus the degree after dropping the first
coordinate. Removing it reduces the dimension by one. This lets us compare
lex order to colex without enumerating the coordinates.
-/
namespace GeneralLex.Bars
open MonomialShadow Finset
open Finset.Colex (toColex)
attribute [-instance] instDecidableEqFin
variable {k d : ℕ}

def rest (x : Exps (k+1)) : Exps k := fun i => x i.succ

theorem split (x : Exps (k+1)) : degree x = x 0 + degree (rest x) := by
  rw [degree,List.ofFn_succ,List.sum_cons]; rfl

theorem zero_missing (k) : (0 : Fin (k+1)) ∉ univ.map (Fin.succEmb k) := by
  rintro h
  obtain ⟨i,_,e⟩ := mem_map.mp h
  exact (Fin.succ_ne_zero i) e

theorem all (k) : (univ : Finset (Fin (k+1))) = insert 0 (univ.map (Fin.succEmb k)) := by
  ext i
  induction i using Fin.cases with
  | zero => simp
  | succ i => exact iff_of_true (mem_univ _) (mem_insert_of_mem (mem_map.mpr ⟨i,mem_univ _,rfl⟩))

theorem sum (x : Exps k) : degree x = ∑ i, x i := by
  induction k with
  | zero => simp [degree]
  | succ k ih =>
    rw [split,all,sum_insert (zero_missing _),sum_map,ih]
    rfl

theorem deg_zero {x : Exps k} : degree x = 0 ↔ ∀ i, x i = 0 := by
  simp [sum,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]

theorem deg_bump (x : Exps k) (i : Fin k) : degree (bump x i) = degree x + 1 := by
  simp [sum,bump,sum_add_distrib]

theorem deg_move (x : Exps k) {i j : Fin k} (lt : i < j) (pos : 0 < x j) :
    degree (move x j i) = degree x := by
  apply Nat.add_right_cancel (m := 1)
  rw [← deg_bump _ j,← deg_bump x i,bump_move x lt pos]

private theorem consLE {a b : Nat} {x y : List Nat} :
    a::x ≤ b::y ↔ a < b ∨ a=b ∧ x ≤ y := by
  rw [le_iff_lt_or_eq,le_iff_lt_or_eq (a:=x)]
  change List.Lex (· < ·) (a::x) (b::y) ∨ a::x = b::y ↔
    a < b ∨ a=b ∧ (List.Lex (· < ·) x y ∨ x=y)
  rw [List.cons_lex_cons_iff,List.cons.injEq, and_or_left, or_assoc]

theorem lex_parts (x y : Exps (k+1)) :
    leLex x y ↔ x 0 < y 0 ∨ x 0 = y 0 ∧ leLex (rest x) (rest y) := by
  rw [leLex,List.ofFn_succ (f:=x),List.ofFn_succ (f:=y),consLE]
  rfl

theorem early (x y : Exps k) (i : Fin k) (lt : x i < y i)
    (same : ∀ j, j < i → x j = y j) : leLex x y := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    rw [lex_parts]
    induction i using Fin.cases with
    | zero => exact Or.inl lt
    | succ i =>
      exact Or.inr ⟨same _ (Fin.succ_pos i),ih (rest x) (rest y) i lt
        (fun j h => same j.succ (Fin.succ_lt_succ_iff.mpr h))⟩

theorem stable_top {L : Family k} (t : Top d L) : Stable L := by
  intro x hx i j lt pos
  apply t.2 x hx
  · exact (deg_move x lt pos).trans (t.1 x hx)
  · refine early _ _ i (by simp [move,lt.ne]) ?_
    intro l ll
    simp [move,ll.ne,(ll.trans lt).ne]

def bars : {k : ℕ} → Exps (k+1) → Finset ℕ
  | 0, _ => ∅
  | k+1, x => insert (k + degree (rest x)) (bars (rest x))

theorem bound (x : Exps (k+1)) : ∀ i ∈ bars x, i < k + degree x := by
  induction k with
  | zero => simp [bars]
  | succ k ih =>
    intro i hi
    rw [bars] at hi
    rw [split x]
    rcases mem_insert.mp hi with eq|mem
    · omega
    · have := ih (rest x) i mem; omega

theorem fresh (x : Exps (k+1)) : k + degree x ∉ bars x :=
  fun h => (lt_irrefl _ (bound _ _ h))

theorem card (x : Exps (k+1)) : (bars x).card = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [bars,card_insert_of_not_mem (fresh _),ih]

theorem decode (s : Finset ℕ) (sz : s.card = k) (b : ∀ i ∈ s, i < k+d) :
    ∃ x : Exps (k+1), degree x = d ∧ bars x = s := by
  induction k generalizing s d with
  | zero =>
    refine ⟨fun _ => d, by simp [degree,List.ofFn_succ], ?_⟩
    exact (card_eq_zero.mp sz).symm
  | succ k ih =>
    have pos : s.Nonempty := card_pos.mp (by omega)
    let m := s.max' pos
    have hm : m ∈ s := max'_mem _ _
    have len : (s.erase m).card = k := by rw [card_erase_of_mem hm, sz]; omega
    have less : ∀ i ∈ s.erase m, i < m := by
      intro i hi
      obtain ⟨ne,mem⟩ := mem_erase.mp hi
      exact lt_of_le_of_ne (le_max' _ i mem) ne
    have sub : s.erase m ⊆ range m := fun i hi => mem_range.mpr (less i hi)
    have lim : k ≤ m := by simpa [len] using card_le_card sub
    have high := b m hm
    obtain ⟨y,hy,ey⟩ := ih (d:=m-k) _ len (by rw [Nat.add_sub_of_le lim]; exact less)
    let x : Exps (k+1+1) := Fin.cons (d-(m-k)) y
    have eq : rest x = y := by funext i; simp [rest,x]
    have head : x 0 = d-(m-k) := by simp [x]
    refine ⟨x,?_,?_⟩
    · rw [split,eq,hy,head]; omega
    · rw [bars,eq,ey,hy,Nat.add_sub_of_le lim,insert_erase hm]

theorem reverse {x y : Exps (k+1)} (eq : degree x = degree y)
    (co : toColex (bars x) ≤ toColex (bars y)) : leLex y x := by
  induction k with
  | zero =>
    simp [leLex,degree,List.ofFn_succ] at eq ⊢
    rw [eq]
  | succ k ih =>
    rw [bars,bars] at co
    let a := k + degree (rest x)
    let b := k + degree (rest y)
    have ab : a ≤ b := by
      apply Nat.le_of_not_gt
      intro gt
      have na : a ∉ insert b (bars (rest y)) := by
        intro mem
        rcases mem_insert.mp mem with h | h
        · omega
        · exact (not_lt_of_ge gt.le) (bound _ _ h)
      obtain ⟨i,hi,_,le⟩ := co (mem_insert_self _ _) na
      rcases mem_insert.mp hi with h|h
      · exact (not_le_of_gt gt) (le.trans h.le)
      · exact (not_lt_of_ge (gt.le.trans le)) (bound _ _ h)
    rw [split x,split y] at eq
    rw [lex_parts]
    dsimp [a,b] at ab
    rcases ab.lt_or_eq with lt|same
    · exact Or.inl (by omega)
    · refine Or.inr ⟨by omega,ih (x:=rest x) (y:=rest y) (by omega) ?_⟩
      rw [same] at co
      intro i hi ni
      have less := bound _ _ hi
      have neq : i ≠ k + degree (rest y) := by omega
      obtain ⟨j,hj,nj,le⟩ := co (mem_insert_of_mem hi)
        (by simp only [mem_insert,not_or]; exact ⟨neq,ni⟩)
      exact ⟨j,(mem_insert.mp hj).resolve_left (fun h => nj (h ▸ mem_insert_self ..)),
        fun h => nj (mem_insert_of_mem h),le⟩

end GeneralLex.Bars
