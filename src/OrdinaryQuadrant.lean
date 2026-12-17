import proofs.Basic

/- The unit-base ordinary quadrant of the C-081 appendix. All finite legal
   sequences are quantified over directly, with no cap on future moves. -/
namespace OrdinaryQuadrant
open TreeResearch
abbrev Cell := Nat × Nat
def below (a b : Cell) := a.1 ≤ b.1 ∧ a.2 ≤ b.2
def weight (a : Cell) := 1+a.1+a.2
abbrev Play := Legal below weight
def Covered (p r : Nat) (extra xs : List Cell) :=
  ∀ z ∈ xs, z.1 < p ∨ z.2 < r ∨ z ∈ extra

def rect (a b m n : Nat) : List Cell :=
  (List.range m).flatMap (fun i => (List.range n).map (fun j => (a+i,b+j)))

theorem rectLength (a b m n : Nat) : (rect a b m n).length = m*n := by
  induction m with
  | zero => simp [rect]
  | succ m ih =>
    simp [rect,List.range_succ,List.flatMap_append,Nat.add_mul] at ih ⊢
    omega

theorem inRect (z : Cell) {a b m n : Nat}
    (x : a ≤ z.1 ∧ z.1 < a+m) (y : b ≤ z.2 ∧ z.2 < b+n) :
    z ∈ rect a b m n := by
  apply List.mem_flatMap.mpr
  refine ⟨z.1-a,List.mem_range.mpr (by omega),List.mem_map.mpr ?_⟩
  exact ⟨z.2-b,List.mem_range.mpr (by omega),Prod.ext (by dsimp; omega) (by dsimp; omega)⟩

def afterCut (p r : Nat) (x : Cell) (extra : List Cell) :=
  extra ++ rect x.1 r (p-x.1) (x.2-r) ++ rect p x.2 (x.1-p) (r-x.2)

theorem coverCut {p r : Nat} {x : Cell} {xs extra : List Cell}
    (cover : Covered p r extra (x::xs)) (bad : ∀ z ∈ xs, ¬below x z) :
    Covered (min p x.1) (min r x.2) (afterCut p r x extra) xs := by
  intro z hz
  by_cases smallX : z.1 < min p x.1
  · exact Or.inl smallX
  by_cases smallY : z.2 < min r x.2
  · exact Or.inr (Or.inl smallY)
  right; right
  have no := bad z hz
  simp only [below,not_and] at no
  simp only [afterCut,List.mem_append]
  rcases cover z (List.mem_cons_of_mem _ hz) with h | h | h
  · left; right; apply inRect <;> constructor <;> omega
  · right; apply inRect <;> constructor <;> omega
  · exact Or.inl (Or.inl h)

theorem linearPow (k : Nat) : k+1 ≤ 2^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

theorem pay (B A : Nat) (h : B+2 ≤ A) (d : Nat) (pos : 0<d) :
    A+1+d*B+d*d ≤ 2^d*A := by
  cases d with
  | zero => omega
  | succ k =>
    induction k with
    | zero => simp <;> omega
    | succ k ih =>
      let d := k+1
      specialize ih (by omega)
      change A+1+d*B+d*d ≤ 2^d*A at ih
      change A+1+(d+1)*B+(d+1)*(d+1) ≤ 2^(d+1)*A
      have extra : B+2*d+1 ≤ 2^d*A := by
        have t := Nat.mul_le_mul_right A (linearPow d)
        have u := Nat.mul_le_mul_left d (by omega : 2≤A)
        rw [Nat.add_mul] at t
        omega
      rw [Nat.pow_succ,Nat.mul_assoc,show 2*A=A+A by omega,Nat.mul_add]
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
      omega

/-- Bound one strip cut; the other orientation has identical arithmetic. -/
theorem stripCost {k k' w e d t : Nat} (clock : k+2≤w) (drop : k=k'+d)
    (pos : 0<d) (span : t+1≤w-k+d) :
    2^k'*(w+1+(e+d*t)-k'+2) ≤ 2^k*(w+e-k+2) := by
  let B := w-k
  let A := w+e-k+2
  have a : B+2 ≤ A := by dsimp [B,A]; omega
  have budget := pay B A a d pos
  have avail : t+1 ≤ B+d := span
  have u := Nat.mul_le_mul_left d avail
  simp only [Nat.mul_add,Nat.mul_one] at u
  have inside : w+1+(e+d*t)-k'+2 ≤ 2^d*A := by
    dsimp only [A] at *
    omega
  rw [drop,Nat.pow_add,Nat.mul_assoc]
  dsimp [A] at inside
  rw [drop] at inside
  exact Nat.mul_le_mul_left _ inside

theorem anyCutCost {p r w e : Nat} {x : Cell} (clock : p+r+2≤w)
    (afford : weight x ≤ w) (hit : x.1 < p ∨ x.2 < r) :
    let k' := min p x.1 + min r x.2
    2^k'*(w+1+(e+(p-x.1)*(x.2-r)+(x.1-p)*(r-x.2))-k'+2) ≤
      2^(p+r)*(w+e-(p+r)+2) := by
  dsimp only
  unfold weight at afford
  by_cases hp : x.1<p <;> by_cases hr : x.2<r
  · have h1 := Nat.min_eq_right (Nat.le_of_lt hp)
    have h2 := Nat.min_eq_right (Nat.le_of_lt hr)
    rw [h1,h2,Nat.sub_eq_zero_of_le (Nat.le_of_lt hr),Nat.sub_eq_zero_of_le (Nat.le_of_lt hp)]
    simp only [Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
    have result := stripCost (k:=p+r) (k':=x.1+x.2) (e:=e) (d:=p+r-(x.1+x.2))
      (t:=0) clock (by omega) (by omega) (by omega)
    simpa using result
  · rw [Nat.min_eq_right (Nat.le_of_lt hp),Nat.min_eq_left (by omega : r≤x.2),
      Nat.sub_eq_zero_of_le (Nat.le_of_lt hp)]
    simp only [Nat.zero_mul,Nat.add_zero]
    exact stripCost clock (by omega) (by omega) (by omega)
  · rw [Nat.min_eq_left (by omega : p≤x.1),Nat.min_eq_right (Nat.le_of_lt hr),
      Nat.sub_eq_zero_of_le (Nat.le_of_lt hr)]
    simp only [Nat.mul_zero,Nat.add_zero]
    rw [Nat.mul_comm (x.1-p)]
    exact stripCost clock (by omega) (by omega) (by omega)
  · omega

theorem coverUpper {xs : List Cell} {p r w : Nat} {extra : List Cell}
    (legal : Play w xs) (cover : Covered p r extra xs) (clock : p+r+2≤w) :
    w+xs.length+2 ≤ 2^(p+r)*(w+extra.length-(p+r)+2) := by
  induction xs generalizing p r w extra with
  | nil =>
    simp only [List.length_nil,Nat.add_zero]
    let A := w+extra.length-(p+r)+2
    have size : w+2 ≤ A+(p+r) := by dsimp [A]; omega
    have h := Nat.mul_le_mul_right A (linearPow (p+r))
    have h' := Nat.mul_le_mul_left (p+r) (by dsimp [A]; omega : 1≤A)
    rw [Nat.add_mul,Nat.one_mul] at h
    simp only [Nat.mul_one] at h'
    change w+2 ≤ 2^(p+r)*A
    omega
  | cons x xs ih =>
    obtain ⟨afford,bad,tail⟩ := legal
    by_cases hit : x.1<p ∨ x.2<r
    · have ub := ih tail (coverCut cover bad) (by omega)
      have cost := anyCutCost (e:=extra.length) clock afford hit
      simp only [afterCut,List.length_append,rectLength] at ub
      simp only [List.length_cons]
      omega
    · have hx := cover x (List.mem_cons_self ..)
      have mem : x ∈ extra := hx.elim (fun h => (hit (Or.inl h)).elim) (fun h => h.resolve_left (fun e => hit (Or.inr e)))
      have cov : Covered p r (extra.erase x) xs := by
        intro z hz
        rcases cover z (List.mem_cons_of_mem x hz) with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · have neq : z ≠ x := by
            rintro rfl
            exact bad z hz ⟨Nat.le_refl _,Nat.le_refl _⟩
          exact Or.inr (Or.inr ((List.mem_erase_of_ne neq).mpr h))
      have ub := ih tail cov (by omega)
      have len := List.length_erase_of_mem mem
      have eq : w+1+(extra.erase x).length-(p+r)+2 = w+extra.length-(p+r)+2 := by
        have positive := List.length_pos_of_mem mem
        omega
      rw [eq] at ub
      simp only [List.length_cons]
      omega

theorem allUpper {xs : List Cell} {s : Nat} (legal : Play s xs) :
    s+xs.length+2 ≤ 2^(s+1) := by
  cases xs with
  | nil =>
    simp only [List.length_nil,Nat.add_zero]
    exact linearPow (s+1)
  | cons x xs =>
    obtain ⟨afford,bad,tail⟩ := legal
    unfold weight at afford
    have cov : Covered x.1 x.2 [] xs := by
      intro z hz
      have h := bad z hz
      simp only [below,not_and] at h
      by_cases c : z.1<x.1
      · exact Or.inl c
      · exact Or.inr (Or.inl (by have := h (by omega); omega))
    let k := x.1+x.2
    let t := s-1-k
    have idx : s+1=k+(t+2) := by dsimp [k,t]; omega
    have coef : s+1+(0:Nat)-k+2=t+4 := by dsimp [k,t]; omega
    have upper := coverUpper tail cov (by omega)
    simp only [List.length_nil] at upper
    change s+1+xs.length+2 ≤ 2^k*(s+1+0-k+2) at upper
    rw [coef] at upper
    have h := linearPow t
    have po := Nat.two_pow_pos t
    have shift : t+4 ≤ 2^(t+2) := by rw [Nat.pow_succ,Nat.pow_succ]; omega
    have fit := Nat.mul_le_mul_left (2^k) shift
    rw [idx,Nat.pow_add]
    simp only [List.length_cons]
    omega

def row (i : Nat) : Nat → List Cell
  | 0 => []
  | m+1 => (i,m)::row i m

theorem rowLength (i m : Nat) : (row i m).length=m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [row,ih]

theorem rowMember {i m : Nat} {z : Cell} (h : z∈row i m) : z.1=i ∧ z.2<m := by
  induction m with
  | zero => simp [row] at h
  | succ m ih =>
    rcases List.mem_cons.mp h with rfl | mem
    · exact ⟨rfl,Nat.lt_succ_self _⟩
    · obtain ⟨a,b⟩ := ih mem
      exact ⟨a,by omega⟩

theorem rowPlay {i m w : Nat} (fits : i+m≤w) : Play w (row i m) := by
  induction m generalizing w with
  | zero => trivial
  | succ m ih =>
    refine ⟨by dsimp [weight]; omega,?_,ih (by omega)⟩
    intro z hz cmp
    have less := (rowMember hz).2
    exact Nat.not_le_of_lt less cmp.2

theorem appendPlay {xs ys : List Cell} {w : Nat} (a : Play w xs)
    (b : Play (w+xs.length) ys) (cross : ∀ x∈xs, ∀ y∈ys, ¬below x y) :
    Play w (xs++ys) := by
  induction xs generalizing w with
  | nil => simpa using b
  | cons x xs ih =>
    refine ⟨a.1,?_,?_⟩
    · intro z hz
      exact (List.mem_append.mp hz).elim (a.2.1 z) (cross x (by simp) z)
    · apply ih a.2.2
      · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using b
      · exact fun z hz => cross z (List.mem_cons_of_mem _ hz)

theorem reachColumns (m w : Nat) (sized : m≤w) :
    ∃ xs, Play w xs ∧ (∀ z∈xs, z.1<m) ∧ w+xs.length+2=2^m*(w-m+2) := by
  induction m generalizing w with
  | zero => exact ⟨[],trivial,by simp,by simp⟩
  | succ m ih =>
    let line := row m (w-m)
    have len : line.length=w-m := rowLength ..
    let t := w+line.length
    obtain ⟨ys,hy,small,clock⟩ := ih t (by dsimp [t]; omega)
    have hp : Play w line := rowPlay (by omega)
    refine ⟨line++ys, appendPlay hp hy ?_, ?_, ?_⟩
    · intro x hx y hy' cmp
      have a := (rowMember hx).1
      have b := small y hy'
      have c := cmp.1
      omega
    · intro z hz
      rcases List.mem_append.mp hz with h | h
      · have := (rowMember h).1
        omega
      · have := small z h
        omega
    · have c : t-m+2 = 2*(w-(m+1)+2) := by dsimp [t]; omega
      rw [c] at clock
      simp only [List.length_append,Nat.pow_succ,Nat.mul_assoc]
      dsimp [t] at clock
      omega

/-- Exact next turn and optimality over *every* legal finite play. The
    associated absolute last turn is 2^(s+1)-3. -/
theorem exactClock (s : Nat) :
    (∃ xs, Play s xs ∧ s+xs.length+2=2^(s+1)) ∧
    (∀ xs, Play s xs → s+xs.length+2≤2^(s+1)) := by
  obtain ⟨xs,legal,_,eq⟩ := reachColumns s s (Nat.le_refl _)
  refine ⟨⟨xs,legal,?_⟩,fun _ h => allUpper h⟩
  simpa [Nat.pow_succ] using eq

#print axioms exactClock
end OrdinaryQuadrant
