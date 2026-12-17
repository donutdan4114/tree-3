import TREEn

/-!
A lower bound on the unknown height in Barstein's tower formula.
A comb with m forks encodes a vector in ℕ^(m+1).
At fixed m, the embedding relation on these trees is coordinatewise order.
We exhibit a controlled bad sequence by nested loops on the coordinates.
The resulting endpoint has a closed form in the usual Ackermann function.
-/

namespace TreeThree.Bound
open TreeResearch CombLevels
open CombReplay (fits tower)

/-- The Ackermann–Péter convention, matching Mathlib's two-argument ack. -/
def ack : Nat → Nat → Nat
  | 0 => Nat.succ
  | m+1 => Nat.rec (ack m 1) (fun _ r => ack m r)

theorem ack_zero (n : Nat) : ack 0 n = n+1 := rfl
theorem ack_succ_zero (m : Nat) : ack (m+1) 0 = ack m 1 := rfl
theorem ack_succ_succ (m n : Nat) : ack (m+1) (n+1) = ack m (ack (m+1) n) := rfl

theorem ack_one (n : Nat) : ack 1 n = n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ack_succ_succ, ack_zero, ih]

theorem ack_lower (m n : Nat) : n+1 ≤ ack m n := by
  induction m generalizing n with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    induction n with
    | zero => rw [ack_succ_zero]; exact Nat.le_trans (by decide : 1 ≤ 1+1) (ih _)
    | succ n h =>
      rw [ack_succ_succ]
      exact Nat.le_trans (Nat.succ_le_succ h) (ih _)

theorem ack_step (m n : Nat) : ack m n < ack m (n+1) := by
  cases m with
  | zero => exact Nat.lt_succ_self _
  | succ m => rw [ack_succ_succ]; exact ack_lower _ _

theorem ack_strict (m : Nat) {a b : Nat} (h : a < b) : ack m a < ack m b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with lt|rfl
    · exact Nat.lt_trans (ih lt) (ack_step _ _)
    · exact ack_step _ _

theorem ack_mono_right (m : Nat) {a b : Nat} (h : a ≤ b) : ack m a ≤ ack m b := by
  rcases Nat.lt_or_eq_of_le h with lt|rfl
  · exact Nat.le_of_lt (ack_strict m lt)
  · exact Nat.le_refl _

theorem ack_mono {a b : Nat} (h : a ≤ b) (n : Nat) : ack a n ≤ ack b n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    apply Nat.le_trans ih
    rw [← Nat.add_assoc]
    cases n with
    | zero => rw [ack_succ_zero]; exact Nat.le_of_lt (ack_step _ _)
    | succ n => rw [ack_succ_succ]; exact ack_mono_right _ (ack_lower _ _)

theorem ack_two (n : Nat) : ack 2 n = 2*n+3 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ack_succ_succ, ack_one, ih]; omega

theorem ack_double {m : Nat} (hm : 2 ≤ m) (n : Nat) : 2*n+3 ≤ ack m n := by
  rw [← ack_two]
  exact ack_mono hm n

theorem ack_three (n : Nat) : ack 3 n + 3 = 2^(n+3) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ack_succ_succ, ack_two, show n+1+3=n+3+1 by omega, Nat.pow_succ, ← ih]
    change 2*ack 3 n+3+3=(ack 3 n+3)*2
    omega

theorem ack_four (n : Nat) : ack 4 n + 3 = tower (n+2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ack_succ_succ, ack_three, ih, show n+1+2=n+2+1 by omega]
    rfl

theorem ack_tower {m : Nat} (hm : 4 ≤ m) (n : Nat) : tower (n+2) ≤ ack m n + 3 := by
  rw [← ack_four]
  exact Nat.add_le_add_right (ack_mono hm n) _

private abbrev Play := Legal fits List.sum
private abbrev Dim (m : Nat) (xs : List (List Nat)) := ∀ x ∈ xs, x.length = m

private def bump : List Nat → List Nat
  | [] => []
  | x::xs => (x+1)::xs

private theorem raised {xs : List (List Nat)} {t : Nat}
    (h : Play t xs) : Play (t+1) (xs.map bump) := by
  induction xs generalizing t with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨size,bad,tail⟩ := h
    refine ⟨?_,?_,ih tail⟩
    · cases x <;> simp [bump] at size ⊢; omega
    · intro y hy cmp
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      apply bad z hz
      cases x <;> cases z <;> simp only [bump,fits,Nat.succ_le_succ_iff] at cmp ⊢; exact cmp

private theorem prefixZero {xs : List (List Nat)} {t : Nat}
    (h : Play t xs) : Play t (xs.map (List.cons 0)) :=
  TreeResearch.transfer (List.cons 0) (fun e => e.2) (fun _ => by simp) h

/-- With m coordinates and initial sum budget n+1, the next budget after
the constructed sequence is ack (m+1) n. -/
theorem vectors (m n : Nat) :
    ∃ xs, Play (n+1) xs ∧ Dim m xs ∧ n+1+xs.length = ack (m+1) n := by
  induction m generalizing n with
  | zero =>
    exact ⟨[[]],⟨by simp,by simp,trivial⟩,by simp [Dim],by simp [ack_one]⟩
  | succ m ih =>
    induction n with
    | zero =>
      obtain ⟨xs,h,d,len⟩ := ih 1
      let first := 1 :: List.replicate m 0
      refine ⟨first :: xs.map (List.cons 0), ⟨?_,?_,prefixZero h⟩,?_,?_⟩
      · simp [first]
      · intro y hy cmp
        obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
        exact Nat.not_succ_le_zero 0 cmp.1
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|mem
        · simp [first]
        · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
          simp [d z hz]
      · rw [ack_succ_zero,List.length_cons,List.length_map]; omega
    | succ n step =>
      obtain ⟨xs,legal,d,len⟩ := step
      obtain ⟨ys,next,e,last⟩ := ih (ack (m+1+1) n)
      refine ⟨xs.map bump ++ ys.map (List.cons 0),DecimalExchange.join (raised legal) ?_ ?_,?_,?_⟩
      · rw [List.length_map,show n+1+1+xs.length=ack (m+1+1) n+1 by omega]
        exact prefixZero next
      · intro x hx y hy cmp
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
        obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
        cases a with
        | nil => exact cmp
        | cons a as => exact Nat.not_succ_le_zero a cmp.1
      · intro x hx
        rcases List.mem_append.mp hx with left|right
        · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp left
          have := d z hz
          cases z <;> exact this
        · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp right
          simp [e z hz]
      · rw [ack_succ_succ,List.length_append,List.length_map,List.length_map]; omega

private def word : List Nat → Word
  | [] => ⟨0,[]⟩
  | a::xs => ⟨a,xs⟩

private theorem shape {x : List Nat} {m : Nat} (dim : x.length = m+1) :
    coords (word x) = x ∧ forks (word x) = m ∧ weight (word x) = x.sum + (2*m+1) := by
  cases x with
  | nil => simp at dim
  | cons a xs =>
    simp only [List.length_cons,Nat.succ.injEq] at dim
    simp [word,coords,forks,weight,dim]; omega

private noncomputable def encode (x : List Nat) := tree (word x)

private theorem realize {xs : List (List Nat)} {m t : Nat}
    (d : Dim (m+1) xs) (h : Play t xs) :
    TreeLegal (t+(2*m+1)) (xs.map encode) := by
  induction xs generalizing t with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨cx,fx,sx⟩ := shape (d x (by simp))
    obtain ⟨size,bad,tail⟩ := h
    refine ⟨?_,?_,?_⟩
    · unfold encode; rw [cost,sx]; omega
    · intro y hy cmp
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      obtain ⟨cz,fz,_⟩ := shape (d z (List.mem_cons_of_mem _ hz))
      have step := (coordOrder (fx.trans fz.symm)).mp cmp
      rw [cx,cz] at step
      exact bad z hz step
    · rw [show t+(2*m+1)+1=t+1+(2*m+1) by omega]
      exact ih (fun z hz => d z (List.mem_cons_of_mem _ hz)) tail

/-- The construction in word form, retaining the exact fork count of each term. -/
theorem words (m n : Nat) :
    ∃ xs : List Word, TreeLegal (n+1+(2*m+1)) (xs.map tree) ∧
      (∀ x ∈ xs, forks x = m) ∧ n+1+(2*m+1)+xs.length = ack (m+2) n + (2*m+1) := by
  obtain ⟨xs,h,d,len⟩ := vectors (m+1) n
  refine ⟨xs.map word,?_,?_,?_⟩
  · rw [List.map_map]; exact realize d h
  · intro w hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    exact (shape (d x hx)).2.1
  · rw [List.length_map]
    change n+1+(2*m+1)+xs.length = ack (m+1+1) n + (2*m+1)
    omega

/-- Each allowed dimension and sum budget gives an explicit attainable endpoint. -/
theorem combs (m n : Nat) (hm : 3 ≤ m) :
    ∃ xs, TreeLegal (n+1+(2*m+1)) xs ∧ StandardTree.Permit ThreeOrMore xs ∧
      n+1+(2*m+1)+xs.length = ack (m+2) n + (2*m+1) := by
  obtain ⟨xs,h,d,len⟩ := words m n
  refine ⟨xs.map tree,h,?_,by rw [List.length_map]; exact len⟩
  intro T hT
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hT
  exact ⟨x,canonical _,(d x hx).symm ▸ hm⟩

/-- A family of lower bounds for the unreduced height parameter. -/
theorem height (r m n : Nat) (hm : 3 ≤ m) (fit : n+1+(2*m+1) ≤ TREEn.u r) :
    ack (m+2) n + (2*m+1) ≤ TREEn.w r := by
  obtain ⟨xs,h,ok,len⟩ := combs m n hm
  have cap := (GlobalExchange.peakSpec (TREEn.u r) ThreeOrMore).2 xs
    (TreeResearch.relax h fit) ok
  unfold TREEn.w
  omega

/-- The diagonal Ackermann argument can already be about one third of
Barstein's guaranteed starting turn, via a single fixed fork count. -/
def atTurn (t : Nat) := (t+5)/3

theorem diagonal_of_fit (r k : Nat) (enough : 5 ≤ k)
    (cash : 3*k ≤ TREEn.u r + 2) :
    ack k k + (2*k-3) ≤ TREEn.w r ∧ ack k k < TREEn.w r := by
  have bound := height r (k-2) k (by omega) (by omega)
  rw [show k-2+2=k by omega] at bound
  omega

theorem diagonal_at (r t : Nat) (large : 10 ≤ t) (cash : t+3 ≤ TREEn.u r) :
    ack (atTurn t) (atTurn t) + (2*atTurn t-3) ≤ TREEn.w r ∧
    ack (atTurn t) (atTurn t) < TREEn.w r :=
  diagonal_of_fit r (atTurn t) (by unfold atTurn; omega) (by unfold atTurn; omega)

theorem diagonal (r : Nat) :
    ack (atTurn (tower 250)) (atTurn (tower 250)) + (2*(atTurn (tower 250))-3) ≤ TREEn.w r ∧
    ack (atTurn (tower 250)) (atTurn (tower 250)) < TREEn.w r :=
  diagonal_at r (tower 250)
    (Nat.le_trans (by decide : 10 ≤ 250+2) (TowerResidues.grow 250))
    (Nat.le_trans (MultiOrder.large r) (Nat.le_add_right _ _))

/-- Lower bound for the height in the three-label case. -/
theorem three : ack (atTurn (tower 250)) (atTurn (tower 250)) < TREEn.w 0 := (diagonal 0).2

#print axioms three
end TreeThree.Bound
