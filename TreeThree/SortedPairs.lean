import TreeThree.Sorted
import Exchange
import NativeChildren

/-!
The exact endpoint of sorted pairs. A first pair (p,q) confines
the later rows at or above p to a finite triangle, or to a rectangle
when the number of rows was bounded. Charge those finite regions first.
Lower bounds play complete rows from the top down.
-/
namespace TreeThree.Sorted
open TreeResearch

private def tri (p : Nat) : Nat → List Pair
  | 0 => []
  | s+1 => tri p s ++ (List.range (s+1)).map (fun i => (p+i,p+s))

private theorem dStep (s : Nat) : delta (s+1) = delta s + s+1 := by
  unfold delta
  have e : (s+1)*(s+1+1) = s*(s+1)+2*s+2 := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  omega

private theorem triLen (p s : Nat) : (tri p s).length = delta s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [tri,List.length_append,ih,List.length_map,List.length_range,dStep]
    omega

private theorem triMem {p s : Nat} {x : Pair} (h : p ≤ x.1 ∧ x.1 ≤ x.2 ∧ x.2 < p+s) :
    x ∈ tri p s := by
  induction s with
  | zero => omega
  | succ s ih =>
    rw [tri,List.mem_append]
    by_cases e : x.2=p+s
    · exact .inr (List.mem_map.mpr ⟨x.1-p,List.mem_range.mpr (by omega),Prod.ext (by simp; omega) e.symm⟩)
    · exact .inl (ih (by omega))

theorem triangle {s p : Nat} {xs : List Pair} (nd : xs.Nodup)
    (range : ∀ x ∈ xs, p ≤ x.1 ∧ x.1 ≤ x.2 ∧ x.2 < p+s) :
    xs.length ≤ delta s := by
  rw [←triLen p s]
  exact NativeChildren.count nd (fun x hx => triMem (range _ hx))

private theorem rectangle {m s p : Nat} {xs : List Pair} (nd : xs.Nodup)
    (range : ∀ x ∈ xs, p ≤ x.1 ∧ x.1 < p+m ∧ p ≤ x.2 ∧ x.2 < p+s) :
    xs.length ≤ m*s := by
  let box (m : Nat) := (List.range m).flatMap (fun i =>
    (List.range s).map (fun j => (p+i,p+j)))
  have len (r : Nat) : (box r).length = r*s := by
    unfold box
    induction r with
    | zero => simp
    | succ r ih =>
      rw [List.range_succ,List.flatMap_append,List.length_append,ih,Nat.succ_mul]
      simp
  rw [←len m]
  apply NativeChildren.count nd
  intro x hx
  have := range x hx
  exact List.mem_flatMap.mpr ⟨x.1-p,List.mem_range.mpr (by omega),List.mem_map.mpr
    ⟨x.2-p,List.mem_range.mpr (by omega),Prod.ext (by simp; omega) (by simp; omega)⟩⟩

private theorem dLow (s : Nat) : s ≤ delta s := by
  induction s with
  | zero => exact Nat.zero_le _
  | succ s ih => rw [dStep]; omega

private theorem triBudget (s : Nat) :
    s+delta s+6 ≤ (6+2*(s%2))*2^(s/2) := by
  match s with
  | 0 => decide
  | 1 => decide
  | s+2 =>
    have ih := triBudget s
    have := dLow s
    rw [dStep,dStep,show (s+2)%2 = s%2 by omega,show (s+2)/2=s/2+1 by omega,
      Nat.pow_succ,←Nat.mul_assoc]
    omega

private theorem sqBudget (m : Nat) (hm : 1 ≤ m) : 2*(m*m)+4 ≤ (2^m)*3 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction k with
  | zero => decide
  | succ k ih =>
    rw [←Nat.add_assoc,Nat.pow_succ,Nat.mul_right_comm (2^(1+k)) 2 3]
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at *
    omega

private theorem rectBudget {m s : Nat} (hm : 1 ≤ m) (fit : 2*m ≤ s+2) :
    s+m*s+6 ≤ 2^m*(s+5-2*m) := by
  have e := sqBudget m hm
  have f := Nat.mul_le_mul_right (s+2-2*m) (show m+1 ≤ 2^m from Nat.lt_two_pow_self)
  rw [show s+5-2*m=s+2-2*m+3 by omega,Nat.mul_add]
  have g : m*(s+2-2*m)+2*(m*m) = m*s+2*m := by
    have := congrArg (m*·) (show (s+2-2*m)+2*m=s+2 by omega)
    dsimp only at this
    rw [Nat.mul_add,Nat.mul_left_comm m 2 m,Nat.mul_add,Nat.mul_comm m 2] at this
    exact this
  rw [Nat.add_mul,Nat.one_mul] at f
  omega

private theorem decompose {p m t h : Nat} (fit : 2*p ≤ t)
    (paid : t-2*p+h+6 ≤ 2^m*(t-2*p+5-2*m)) :
    P p (t+1+h) ≤ P (p+m) t := by
  rw [P,P,Nat.pow_add,Nat.mul_assoc,show t+5-2*(p+m)=t-2*p+5-2*m by omega]
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (by omega)) _

private theorem exactRow {p t : Nat} (fit : 2*p ≤ t) :
    P p (t+(t-2*p+1)) = P (p+1) t := by
  rw [P,P,Nat.pow_succ,Nat.mul_assoc,show t+(t-2*p+1)+5-2*p=2*(t+5-2*(p+1)) by omega]

private theorem fullRows (t : Nat) : P (t/2+1) t = F t := by
  rw [P,F,Nat.pow_succ,Nat.mul_assoc,
    show 2*(t+5-2*(t/2+1))=6+2*(t%2) by omega,Nat.mul_comm]

private def row (p : Nat) : Nat → List Pair
  | 0 => []
  | n+1 => (p,p+n) :: row p n

private theorem rowSpec (p n : Nat) :
    (row p n).length=n ∧ ∀ x ∈ row p n, x.1=p ∧ p ≤ x.2 ∧ x.2 < p+n := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    refine ⟨by rw [row,List.length_cons,ih.1],?_⟩
    intro x h
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨rfl,Nat.le_add_right _ _,by dsimp; omega⟩
    · have := ih.2 _ h
      omega

private theorem rowPlay (p n t : Nat) (fit : 2*p+n ≤ t+1) :
    Legal lePair weight t (row p n) := by
  induction n generalizing t with
  | zero => trivial
  | succ n ih =>
    refine ⟨by simp [weight]; omega,?_,ih (t+1) (by omega)⟩
    intro y hy cmp
    exact Nat.not_le_of_gt ((rowSpec _ _).2 _ hy).2.2 cmp.2

theorem rowsLower (k t : Nat) (h : 2*k ≤ t+2) :
    ∃ xs, Rows k t xs ∧ t+xs.length+1 = P k t := by
  induction k generalizing t with
  | zero => exact ⟨[],⟨⟨trivial,by simp⟩,by simp⟩,by simp [P]⟩
  | succ k ih =>
    let n := t-2*k+1
    have first := rowPlay k n t (by unfold n; omega)
    obtain ⟨len,form⟩ := rowSpec k n
    obtain ⟨xs,⟨⟨tail,srt⟩,bound⟩,clock⟩ := ih (t+n) (by omega)
    rw [←len] at tail
    refine ⟨row k n ++ xs,⟨⟨DecimalExchange.join first tail ?_,?_⟩,?_⟩,?_⟩
    · intro x hx y hy cmp
      have := (form x hx).1
      have := bound y hy
      have := cmp.1
      omega
    · intro x hx
      rcases List.mem_append.mp hx with a|a
      · have := form x a
        unfold sorted; omega
      · exact srt x a
    · intro x hx
      rcases List.mem_append.mp hx with a|a
      · have := form x a; omega
      · exact Nat.lt_succ_of_lt (bound x a)
    · rw [List.length_append,len,←Nat.add_assoc,clock]
      exact exactRow (by omega)

theorem pairLower (t : Nat) : ∃ xs, Pairs t xs ∧ t+xs.length+1 = F t := by
  obtain ⟨xs,h,eq⟩ := rowsLower (t/2+1) t (by omega)
  exact ⟨xs,h.1,eq.trans (fullRows t)⟩

private theorem distinct {xs : List Pair} {t : Nat}
    (h : Legal lePair weight t xs) : xs.Nodup := by
  induction xs generalizing t with
  | nil => exact .nil
  | cons x xs ih =>
    exact List.nodup_cons.mpr ⟨fun mem => h.2.1 x mem ⟨Nat.le_refl _,Nat.le_refl _⟩,ih h.2.2⟩

private theorem cut {x : Pair} {t : Nat} {xs : List Pair} (ok : Pairs t (x::xs)) :
    ∃ ys zs : List Pair, Rows x.1 (t+1+zs.length) ys ∧
      xs.length=ys.length+zs.length ∧ zs.Nodup ∧
      ∀ z ∈ zs, z ∈ xs ∧ x.1 ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 < x.2 := by
  let keep (y : Pair) := decide (y.1 < x.1)
  let ys := xs.filter keep
  let zs := xs.filter (fun y => !(keep y))
  refine ⟨ys,zs,⟨⟨DecimalExchange.insidePlay _ _ keep ok.1.2.2,?_⟩,?_⟩,?_,
    List.Pairwise.filter _ (distinct ok.1.2.2),?_⟩
  · intro y hy
    exact ok.2 y (.tail _ (List.mem_filter.mp hy).1)
  · intro y hy
    exact of_decide_eq_true (List.mem_filter.mp hy).2
  · unfold ys zs
    clear ok
    induction xs with
    | nil => rfl
    | cons y xs ih => cases hy : keep y <;> simp [List.filter_cons,hy] <;> omega
  · intro z hz
    obtain ⟨mem,test⟩ := List.mem_filter.mp hz
    have ge : x.1 ≤ z.1 := by simpa [keep] using test
    exact ⟨mem,ge,ok.2 z (.tail _ mem),Nat.lt_of_not_ge
      (fun h => ok.1.2.1 z mem ⟨ge,h⟩)⟩

theorem rowsUpper {k t : Nat} {xs : List Pair} (h : 2*k ≤ t+2) (ok : Rows k t xs) :
    t+xs.length+1 ≤ P k t := by
  induction k using Nat.strongRecOn generalizing t xs with
  | ind k ih =>
    cases xs with
    | nil =>
      obtain ⟨ys,_,len⟩ := rowsLower k t h
      rw [←len,List.length_nil]; omega
    | cons x xs =>
      have lt := ok.2 x (.head _)
      have fit : x.1+x.2 ≤ t := ok.1.1.1
      have ord : x.1 ≤ x.2 := ok.1.2 x (.head _)
      obtain ⟨ys,zs,lower,len,nd,range⟩ := cut ok.1
      let m := k-x.1
      let s := t-2*x.1
      have lim : zs.length ≤ m*s := by
        apply rectangle (p:=x.1) nd
        intro y hy
        obtain ⟨mem,ge,ordY,ltY⟩ := range y hy
        have := ok.2 y (.tail _ mem)
        unfold m s
        omega
      have budget := rectBudget (show 1 ≤ m by unfold m; omega)
        (show 2*m ≤ s+2 by unfold m s; omega)
      have endp := ih x.1 lt (by omega) lower
      rw [List.length_cons,len,show k = x.1+m by unfold m; omega]
      apply Nat.le_trans _ (decompose (p:=x.1) (m:=m) (t:=t) (h:=zs.length) (by omega) ?_)
      · omega
      · unfold s at *
        omega

theorem pairUpper {t : Nat} {xs : List Pair} (ok : Pairs t xs) : t+xs.length+1 ≤ F t := by
  cases xs with
  | nil =>
    obtain ⟨ys,_,len⟩ := pairLower t
    rw [←len,List.length_nil]; omega
  | cons x xs =>
    have fit : x.1+x.2 ≤ t := ok.1.1
    have ord : x.1 ≤ x.2 := ok.2 x (.head _)
    obtain ⟨ys,zs,lower,len,nd,range⟩ := cut ok
    let s := t-2*x.1
    have lim : zs.length ≤ delta s := by
      apply triangle (p:=x.1) nd
      intro y hy
      obtain ⟨_,ge,ordY,ltY⟩ := range y hy
      unfold s
      omega
    have budget := triBudget s
    have endp := rowsUpper (by omega) lower
    rw [List.length_cons,len,←fullRows t,show t/2+1=x.1+(s/2+1) by unfold s; omega]
    apply Nat.le_trans _ (decompose (p:=x.1) (m:=s/2+1) (t:=t) (h:=zs.length) (by omega) ?_)
    · omega
    · change s+zs.length+6 ≤ 2^(s/2+1)*(s+5-2*(s/2+1))
      rw [Nat.pow_succ,Nat.mul_assoc,show 2*(s+5-2*(s/2+1))=6+2*(s%2) by omega,Nat.mul_comm]
      omega

#print axioms rowsLower
#print axioms rowsUpper
#print axioms pairLower
#print axioms pairUpper
end TreeThree.Sorted
