import TreeThree.Bound

/-!
An exact bound for strictly decreasing lists in lexicographic order. Split at the
first zero head, lower the positive heads by one and drop the zero heads.
For a homogeneous sequence of consecutive total degrees, the last coordinate
can be discarded without losing strict descent.
-/
namespace TupleGreedy
open TreeResearch
open TreeThree.Bound (ack ack_one ack_succ_zero ack_succ_succ ack_mono_right)

private abbrev Play := Legal (fun x y : List Nat => x ≤ y) List.sum
private abbrev Dim (m : Nat) (xs : List (List Nat)) := ∀ x ∈ xs, x.length = m

private theorem consLE {a b : Nat} {x y : List Nat} :
    a::x ≤ b::y ↔ a < b ∨ a=b ∧ x ≤ y := by
  rw [le_iff_lt_or_eq,le_iff_lt_or_eq (a:=x)]
  change List.Lex (· < ·) (a::x) (b::y) ∨ a::x = b::y ↔
    a < b ∨ a=b ∧ (List.Lex (· < ·) x y ∨ x=y)
  rw [List.cons_lex_cons_iff,List.cons.injEq, and_or_left, or_assoc]

private theorem zero_min {x y : List Nat} (h : x.sum = 0)
    (dim : x.length = y.length) : x ≤ y := by
  induction x generalizing y with
  | nil => rw [List.length_eq_zero_iff.mp dim.symm]
  | cons a x ih =>
    cases y with
    | nil => simp at dim
    | cons b y =>
      simp only [List.length_cons,Nat.succ.injEq] at dim
      rw [List.sum_cons] at h
      apply consLE.mpr
      by_cases p : a < b
      · exact Or.inl p
      · exact Or.inr ⟨by omega,ih (by omega) dim⟩

private theorem short {m t : Nat} {xs : List (List Nat)}
    (dim : Dim m xs) (ok : Play t xs) (base : t=0 ∨ m=0) :
    xs.length ≤ 1 := by
  match xs with
  | [] | [_] => simp
  | x::y::ys =>
    obtain ⟨cap,bad,_⟩ := ok
    have dx := dim x (by simp)
    have dy := dim y (by simp)
    have z : x.sum = 0 := by
      rcases base with rfl|rfl
      · omega
      · simp [List.length_eq_zero_iff.mp dx]
    exact (bad y (by simp) (zero_min z (dx.trans dy.symm))).elim

private def raise : List Nat → List Nat
  | [] => []
  | a::x => (a+1)::x

private theorem separate {m t : Nat} {xs : List (List Nat)}
    (dim : Dim (m+1) xs) (ok : Play (t+1) xs) :
    ∃ p q : List (List Nat), xs = p.map raise ++ q.map (List.cons 0) ∧
      Dim (m+1) p ∧ Dim m q ∧ Play t p ∧ Play (t+1+p.length) q := by
  induction xs generalizing t with
  | nil => exact ⟨[],[],rfl,by simp [Dim],by simp [Dim],trivial,trivial⟩
  | cons x xs ih =>
    have dx := dim x (by simp)
    obtain ⟨cap,bad,tail⟩ := ok
    obtain ⟨p,q,eq,dp,dq,lp,lq⟩ :=
      ih (fun y hy => dim y (List.mem_cons_of_mem _ hy)) tail
    subst xs
    cases x with
    | nil => simp at dx
    | cons a x =>
      simp only [List.length_cons,Nat.succ.injEq] at dx
      rw [List.sum_cons] at cap
      cases a with
      | zero =>
        have empty : p = [] := by
          cases p with
          | nil => rfl
          | cons y ys =>
            have dy := dp y (by simp)
            cases y with
            | nil => simp at dy
            | cons b y =>
              exact (bad ((b+1)::y) (by simp [raise])
                (consLE.mpr (Or.inl (Nat.zero_lt_succ _)))).elim
        subst p
        refine ⟨[],x::q,rfl,by simp [Dim],?_,trivial,?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl|hz
          · exact dx
          · exact dq _ hz
        · refine ⟨by omega,?_,lq⟩
          intro y hy le
          exact bad (0::y) (List.mem_append.mpr (Or.inr (List.mem_map_of_mem hy)))
            (consLE.mpr (Or.inr ⟨rfl,le⟩))
      | succ a =>
        refine ⟨(a::x)::p,q,rfl,?_,dq,?_,?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl|hz
          · simp [dx]
          · exact dp _ hz
        · refine ⟨by rw [List.sum_cons]; omega,?_,lp⟩
          intro y hy le
          have dy := dp y hy
          apply bad (raise y) (List.mem_append.mpr (Or.inl (List.mem_map_of_mem hy)))
          cases y with
          | nil => simp at dy
          | cons b y =>
            simpa only [raise,consLE,Nat.succ_lt_succ_iff,Nat.succ.injEq]
              using le
        · rw [List.length_cons,show t+1+(p.length+1)=t+1+1+p.length by omega]
          exact lq

theorem upper (m n : Nat) (xs : List (List Nat)) (dim : ∀ x ∈ xs, x.length = m)
    (ok : TreeResearch.Legal (fun x y : List Nat => x ≤ y) List.sum (n+1) xs) :
    n+1+xs.length ≤ TreeThree.Bound.ack (m+1) n := by
  induction m generalizing n xs with
  | zero =>
    have := short dim ok (Or.inr rfl)
    rw [ack_one]
    omega
  | succ m ih =>
    induction n generalizing xs with
    | zero =>
      obtain ⟨p,q,eq,dp,dq,lp,lq⟩ := separate dim ok
      have hp := short dp lp (Or.inl rfl)
      have hq := ih p.length q dq (by rw [Nat.add_comm p.length]; exact lq)
      have lim := ack_mono_right (m+1) hp
      rw [eq,List.length_append,List.length_map,List.length_map,ack_succ_zero]
      omega
    | succ n step =>
      obtain ⟨p,q,eq,dp,dq,lp,lq⟩ := separate dim ok
      have hp := step p dp lp
      have hq := ih (n+1+p.length) q dq (by
        rw [show n+1+p.length+1=n+1+1+p.length by omega]
        exact lq)
      have lim := ack_mono_right (m+1) hp
      rw [eq,List.length_append,List.length_map,List.length_map,ack_succ_succ]
      omega

private theorem prefix_sum (m : Nat) (x : List Nat) : (x.take m).sum ≤ x.sum := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    cases x with
    | nil => simp
    | cons a x =>
      simp only [List.take_succ_cons,List.sum_cons]
      exact Nat.add_le_add_left (ih x) _

private theorem prefix_order (m : Nat) {x y : List Nat}
    (dx : x.length = m+1) (dy : y.length = m+1) (h : x.sum ≤ y.sum)
    (le : x.take m ≤ y.take m) : x ≤ y := by
  induction m generalizing x y with
  | zero =>
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp dx
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp dy
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at h
    apply consLE.mpr
    rcases Nat.lt_or_eq_of_le h with lt|rfl
    · exact Or.inl lt
    · exact Or.inr ⟨rfl,le_rfl⟩
  | succ m ih =>
    cases x with
    | nil => simp at dx
    | cons a x =>
      cases y with
      | nil => simp at dy
      | cons b y =>
        simp only [List.length_cons,Nat.succ.injEq] at dx dy
        simp only [List.take_succ_cons,consLE] at le
        apply consLE.mpr
        rcases le with lt|⟨rfl,le⟩
        · exact Or.inl lt
        · rw [List.sum_cons,List.sum_cons] at h
          exact Or.inr ⟨rfl,ih dx dy (by omega) le⟩

private theorem prefix_play {m t : Nat} {xs : List (List Nat)}
    (dim : Dim (m+1) xs) (ok : Play t xs)
    (graded : ∀ i : Fin xs.length, (xs.get i).sum = t+i.val) :
    Play t (xs.map (List.take m)) := by
  induction xs generalizing t with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨cap,bad,tail⟩ := ok
    have rest : ∀ i : Fin xs.length, (xs.get i).sum = t+1+i.val := by
      intro i
      have h := graded i.succ
      change (xs.get i).sum = t+(i.val+1) at h
      omega
    refine ⟨Nat.le_trans (prefix_sum m x) cap,?_,
      ih (fun z hz => dim z (List.mem_cons_of_mem _ hz)) tail rest⟩
    intro y hy le
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    apply bad _ hz
    apply prefix_order m (dim x (by simp)) (dim z (List.mem_cons_of_mem _ hz)) _ le
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hz
    rw [rest]
    omega

theorem homogeneous (m n : Nat) (xs : List (List Nat))
    (dim : ∀ x ∈ xs, x.length = m+1)
    (ok : TreeResearch.Legal (fun x y : List Nat => x ≤ y) List.sum (n+1) xs)
    (graded : ∀ i : Fin xs.length, (xs.get i).sum = n+1+i.val) :
    n+1+xs.length ≤ TreeThree.Bound.ack (m+1) n := by
  have h := upper m n (xs.map (List.take m)) (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    simp [dim x hx]) (prefix_play dim ok graded)
  rw [List.length_map] at h
  exact h

#print axioms upper
#print axioms homogeneous
end TupleGreedy
