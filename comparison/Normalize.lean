import TreeBounds.StructuralGrowth

/-!
Comparison of successor counts and two limit rules through ω².
The weight convention is modelled directly on Cantor normal forms.
This file uses the original Standard.F. It does not import the
independent Lean 4.33 development.
-/
noncomputable section
namespace TreeBounds.Normalize
open Ordinal Function
open scoped Ordinal

def idx (k m : ℕ) : O := ω * (k:O) + (m:O)
def square : O := ω ^ (2:O)

/-- Normal forms below ω². Each copy of ω costs 3, each unit 2,
and each binary sum 1. The zero symbol costs 1. -/
def weight (k m : ℕ) := if k+m = 0 then 1 else 4*k+3*m-1

/-- A largest allowed normal form among all pairs below the limit. -/
def Largest (a : O) (w x k m : ℕ) : Prop :=
  idx k m < a ∧ weight k m ≤ w + 3*(x+1) ∧
    ∀ i j, idx i j < a → weight i j ≤ w + 3*(x+1) → idx i j ≤ idx k m

def row (x : ℕ) := (3*x+10)/4
def tail (x : ℕ) := (3*x+10)%4/3

private theorem boundary (k m : ℕ) : idx k m < idx (k+1) 0 := by
  have h := (isNormal_add_right (ω * (k:O))).strictMono (nat_lt_omega0 m)
  unfold idx
  rw [Nat.cast_succ,mul_add,mul_one,Nat.cast_zero,add_zero]
  exact h

private theorem lex {i j k m : ℕ} (h : i < k ∨ (i = k ∧ j ≤ m)) : idx i j ≤ idx k m := by
  rcases h with lt|⟨rfl,le⟩
  · refine (boundary i j).le.trans ?_
    unfold idx
    rw [Nat.cast_zero,add_zero]
    exact ((isNormal_mul_right omega0_pos).monotone (Nat.cast_le.mpr lt)).trans
      (le_add_right _ _)
  · exact (isNormal_add_right _).monotone (Nat.cast_le.mpr le)

private theorem low (k m : ℕ) : idx k m < square := by
  apply (boundary k m).trans
  have e : square = ω * (ω:O) := by
    have eq : Order.succ (1:O) = 2 := by rw [Order.succ_eq_add_one]; norm_num
    rw [square,←eq,opow_succ,opow_one]
  rw [e,idx,Nat.cast_zero,add_zero]
  exact (isNormal_mul_right omega0_pos).strictMono (nat_lt_omega0 _)

theorem blockChoice (k x : ℕ) :
    Largest (idx (k+1) 0) (weight (k+1) 0) x k (x+2) := by
  refine ⟨boundary _ _,by simp [weight]; omega,?_⟩
  intro i j lt h
  have gg : i ≤ k := by
    by_contra! gt
    exact (not_le_of_gt lt) (lex (i:=k+1) (j:=0) (k:=i) (m:=j) (by omega))
  apply lex
  unfold weight at h
  split_ifs at h <;> omega

/-- ω² has cost 6, one more than the cost of its exponent 2. -/
theorem squareChoice (x : ℕ) : Largest square 6 x (row x) (tail x) := by
  refine ⟨low _ _,by unfold weight row tail; split_ifs <;> omega,?_⟩
  intro i j _ h
  apply lex
  unfold row tail
  unfold weight at h
  split_ifs at h <;> omega

def f (k m : ℕ) := Standard.F (idx k m)

private theorem small : square < S 4 := by
  have h : (2:O) < ω := by simpa using (nat_lt_omega0 2)
  exact ((isNormal_opow one_lt_omega0).strictMono (h.trans (omega_lt_S 4))).trans_eq (epsilon_S 4)

theorem fBlock (k x : ℕ) : f (k+1) 0 x = f k x x := by
  have single : Standard.Entry x ω (x:O) := by
    simpa using (Standard.Entry.powerSucc (n:=x) 0
      (by simpa using (one_lt_omega0 : (1:O)<ω)))
  apply Standard.F_entry _ ((low _ _).trans small).le
  cases k with
  | zero => simpa [idx] using single
  | succ k =>
    have pos : 0 < ((k+1:ℕ):O) := by simp
    have h := Standard.Entry.sum (e:=1) pos
      (by simpa using single : Standard.Entry x (ω ^ (1:O)) (x:O))
    unfold idx
    rw [Nat.cast_succ (k+1),mul_add,mul_one,Nat.cast_zero,add_zero]
    simpa only [opow_one] using h

theorem fSquare (x : ℕ) : Standard.F square x = f x 0 x := by
  have red : (2:O) < ω^(2:O) := by
    have h : (ω:O) < ω^(2:O) := by
      simpa using (isNormal_opow one_lt_omega0).strictMono (show (1:O)<2 by norm_num)
    exact lt_trans (by simpa using (nat_lt_omega0 2 : ((2:ℕ):O) < ω)) h
  apply Standard.F_entry _ small.le
  have eq : Order.succ (1:O) = 2 := by rw [Order.succ_eq_add_one]; norm_num
  simpa only [eq,opow_one,idx,square,Nat.cast_zero,add_zero] using
    (Standard.Entry.powerSucc (n:=x) 1 (by rwa [eq]))

theorem fZero : f 0 0 = Nat.succ := by simp [f,idx]

theorem fSucc (k m x : ℕ) : f k (m+1) x = (f k m)^[x] x := by
  unfold f idx
  rw [Nat.cast_succ,←add_assoc,←Order.succ_eq_add_one,Standard.F_succ]

theorem grow (k m x : ℕ) (p : 0 < x) : x < f k m x := Standard.F_grows _ p

theorem steps (k : ℕ) {x : ℕ} (p : 0 < x) : Monotone (fun m => f k m x) := by
  apply monotone_nat_of_le_succ
  intro m
  rw [fSucc]
  exact (iterate_mono_count (grow k m) p).monotone (show 1 ≤ x from p)

theorem input (k m : ℕ) : StrictMono (f k m) := by
  induction k generalizing m with
  | zero =>
    induction m with
    | zero => rw [fZero]; exact fun _ _ h => Nat.succ_lt_succ h
    | succ m ih =>
      intro x y h
      rw [fSucc,fSucc]
      exact ((ih.iterate x) h).trans_le
        ((iterate_mono_count (grow 0 m) (by omega : 0 < y)).monotone h.le)
  | succ k rec =>
    induction m with
    | zero =>
      intro x y h
      rw [fBlock,fBlock]
      exact (rec x h).trans_le (steps k (by omega : 0 < y) h.le)
    | succ m ih =>
      intro x y h
      rw [fSucc,fSucc]
      exact ((ih.iterate x) h).trans_le
        ((iterate_mono_count (grow _ _) (by omega : 0 < y)).monotone h.le)

/-- Repeat the preceding level x+1 times. -/
def climb (g : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => g
  | m+1 => fun x => (climb g m)^[x+1] x

def P : ℕ → ℕ → ℕ → ℕ
  | 0 => climb Nat.succ
  | k+1 => climb (fun x => P k (x+2) x)

def P2 (x : ℕ) := P (row x) (tail x) x

theorem pSucc (k m x : ℕ) : P k (m+1) x = (P k m)^[x+1] x := by
  cases k <;> rw [P,climb]

theorem pBlock (k x : ℕ) : P (k+1) 0 x = P k (x+2) x := by rw [P,climb]

theorem finite (m x : ℕ) : P 0 m x + 1 = f 0 m (x+1) := by
  induction m generalizing x with
  | zero => rw [P,climb,fZero]
  | succ m rec =>
    have exactIter (t y : ℕ) : (P 0 m)^[t] y + 1 = (f 0 m)^[t] (y+1) := by
      induction t generalizing y with
      | zero => rfl
      | succ t ih => rw [iterate_succ_apply,iterate_succ_apply,ih,rec]
    rw [pSucc,fSucc,exactIter]

private theorem extra {k m x : ℕ} (pos : 3 ≤ x) : f k m x + 2 ≤ f k (m+1) x := by
  rw [fSucc]
  have g := grow k m x (by omega)
  have h := iterate_grows (grow k m) (by omega : 0 < f k m x) 2
  rw [←iterate_succ_apply] at h
  exact h.trans ((iterate_mono_count (grow k m) (by omega : 0<x)).monotone pos)


private theorem liftLower {k m x : ℕ} (pos : 2 ≤ x)
    (prev : ∀ z, 2 ≤ z → f k m (z+1) < P k m z) :
    f k (m+1) (x+1) < P k (m+1) x := by
  rw [fSucc,pSucc]
  have h (t : ℕ) : (f k m)^[t+1] (x+1) < (P k m)^[t+1] x := by
    induction t with
    | zero => exact prev _ pos
    | succ t ih =>
      rw [iterate_succ_apply' (f k m),iterate_succ_apply' (P k m)]
      have big := iterate_grows (grow k m) (by omega : 0<x+1) (t+1)
      exact ((input k m).monotone
        (by omega : (f k m)^[t+1] (x+1) ≤ (P k m)^[t+1] x+1)).trans_lt (prev _ (by omega))
  exact h _

theorem lower (k m x : ℕ) (pos : 2 ≤ x) : f (k+1) m (x+1) < P (k+1) m x := by
  induction k generalizing m x with
  | zero =>
    induction m generalizing x with
    | zero =>
      rw [fBlock,pBlock]
      have e := finite (x+1+1) x
      have h := extra (k:=0) (m:=x+1) (by omega : 3 ≤ x+1)
      change f 0 (x+1) (x+1) < P 0 (x+1+1) x
      omega
    | succ m rec => exact liftLower pos rec
  | succ k ih =>
    induction m generalizing x with
    | zero =>
      rw [fBlock,pBlock]
      exact (steps _ (by omega : 0 < x+1) (by omega : x+1 ≤ x+2)).trans_lt (ih _ _ pos)
    | succ m rec => exact liftLower pos rec

theorem upper (k m x : ℕ) : P k m x + 2 ≤ f k m (x+2) := by
  induction k generalizing m x with
  | zero =>
    rw [show P 0 m x + 2 = P 0 m x + 1 + 1 by omega,finite]
    exact input 0 m (by omega : x+1 < x+2)
  | succ k ih =>
    induction m generalizing x with
    | zero => rw [pBlock,fBlock]; exact ih _ _
    | succ m rec =>
      rw [pSucc,fSucc]
      have h (t : ℕ) : (P (k+1) m)^[t] x + 2 ≤ (f (k+1) m)^[t] (x+2) := by
        induction t with
        | zero => exact le_rfl
        | succ t ih =>
          rw [iterate_succ_apply' (P (k+1) m),iterate_succ_apply' (f (k+1) m)]
          exact (rec _).trans ((input _ _).monotone ih)
      exact (h _).trans ((iterate_mono_count (grow (k+1) m)
        (by omega : 0 < x+2)).monotone (by omega : x+1 ≤ x+2))

theorem across {x : ℕ} (p : 0 < x) : Monotone (fun k => f k 0 x) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [fBlock]
  exact steps _ p (Nat.zero_le _)

private theorem twice {k x : ℕ} (hk : 0 < k) (p : 0 < x) (m : ℕ) :
    2*x ≤ f k m x := by
  refine le_trans ?_ (steps _ p (Nat.zero_le m))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  change 2*x ≤ f (k+1) 0 x
  rw [fBlock]
  refine le_trans ?_ (steps _ p (show 1 ≤ x from p))
  change 2*x ≤ f k (0+1) x
  rw [fSucc, two_mul]
  exact iterate_grows (grow k 0) p x

theorem squareMono : StrictMono (Standard.F square) := by
  intro x y h
  rw [fSquare,fSquare]
  exact (input x 0 h).trans_le (across (by omega : 0 < y) h.le)

theorem before {x : ℕ} (lo : 2 ≤ x) (hi : x ≤ 10) : Standard.F square x < P2 x := by
  have h : x ≤ row x := by unfold row; omega
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (show row x ≠ 0 by omega)
  rw [fSquare,P2,e]
  have a := across (by omega : 0 < x) (show x ≤ k+1 by omega)
  have b := steps (k+1) (by omega : 0 < x) (Nat.zero_le (tail x))
  exact (a.trans b).trans_lt
    ((input (k+1) (tail x) (Nat.lt_succ_self x)).trans (lower k (tail x) x lo))

theorem squeeze {x : ℕ} (lo : 11 ≤ x) :
    Standard.F square (row x) < P2 x ∧
    P2 x + 2 ≤ Standard.F square (row x+1) ∧
    Standard.F square (row x+1) ≤ Standard.F square x := by
  have le : row x+1 ≤ x := by unfold row; omega
  have pos : 0 < row x := by unfold row; omega
  have cost : x+2 ≤ 2*(row x+1) := by unfold row; omega
  have smallm : tail x ≤ row x := by unfold tail; omega
  refine ⟨?_,?_,squareMono.monotone le⟩
  · rw [fSquare,P2]
    obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [e]
    have h : k+1 ≤ x+1 := by omega
    exact ((input (k+1) 0).monotone h).trans_lt
      ((steps _ (by omega : 0 < x+1) (Nat.zero_le (tail x))).trans_lt
       (lower k _ _ (by omega)))
  · rw [fSquare,fBlock]
    apply le_trans (upper (row x) (tail x) x)
    refine le_trans ?_ (steps (row x) (by omega : 0 < row x+1)
      (Nat.succ_le_succ smallm))
    change f (row x) (tail x) (x+2) ≤ f (row x) (tail x+1) (row x+1)
    rw [fSucc]
    refine le_trans ?_ ((iterate_mono_count (grow (row x) (tail x))
      (by omega : 0 < row x+1)).monotone (by omega : 2 ≤ row x+1))
    exact (input _ _).monotone (cost.trans (twice pos (by omega : 0 < row x+1) _))

theorem after {x : ℕ} (lo : 11 ≤ x) : P2 x < Standard.F square x := by
  have h := (squeeze lo).2
  exact (show P2 x < P2 x + 2 by omega).trans_le (h.1.trans h.2)


/-- Successors immediately above the square. At each such level the
extra iteration wins back the input lost at the limit. -/
def later (m : ℕ) := Standard.F (square+(m:O))

private theorem atZero : later 0 = Standard.F square := by simp [later]

private theorem atSucc (m x : ℕ) : later (m+1) x = (later m)^[x] x := by
  unfold later
  rw [Nat.cast_succ,←add_assoc,←Order.succ_eq_add_one,Standard.F_succ]

private theorem laterGrow (m x : ℕ) (p : 0 < x) : x < later m x := Standard.F_grows _ p

private theorem laterMono (m : ℕ) : StrictMono (later m) := by
  induction m with
  | zero => rw [atZero]; exact squareMono
  | succ m ih =>
    intro x y h
    rw [atSucc,atSucc]
    exact ((ih.iterate x) h).trans_le
      ((iterate_mono_count (laterGrow m) (by omega : 0 < y)).monotone h.le)

/-- At least two iterations of a doubling row. -/
private theorem twiceRow {k x : ℕ} (pk : 0 < k) (px : 2 ≤ x) :
    2*f k 0 x ≤ f k 1 x := by
  rw [show 1=0+1 by rfl,fSucc]
  have pos : 0 < x := by omega
  have h := twice pk (pos.trans (grow k 0 x pos)) 0
  exact h.trans ((iterate_mono_count (grow k 0) pos).monotone px)

private theorem doubleSquare {x : ℕ} (pos : 2 ≤ x) :
    2*Standard.F square x ≤ Standard.F square (x+1) := by
  rw [fSquare,fSquare,fBlock]
  exact ((twiceRow (k:=x) (by omega) pos).trans ((input x 1).monotone (by omega : x ≤ x+1))).trans
    (steps _ (by omega : 0<x+1) (by omega : 1 ≤ x+1))

private theorem initial {x : ℕ} (pos : 11 ≤ x) : 2*x ≤ P2 x := by
  have a : 2 ≤ row x := by unfold row; omega
  have b : 2*row x ≥ x := by unfold row; omega
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (show row x ≠ 0 by omega)
  have h : 2*row x ≤ f k 0 (row x) := twice (by omega) (by omega) _
  have h' : 2*f k 0 (row x) ≤ Standard.F square (row x) := by
    rw [fSquare,e,fBlock]
    exact (twiceRow (by omega) (by omega)).trans (steps _ (by omega) (by omega))
  exact (show 2*x ≤ Standard.F square (row x) by omega).trans (squeeze pos).1.le


private theorem enough (m : ℕ) {x : ℕ} (p : 11 ≤ x) :
    2*x ≤ climb P2 m x := by
  induction m generalizing x with
  | zero => exact initial p
  | succ m ih =>
    have h (i : ℕ) : 2*x ≤ (climb P2 m)^[i+1] x := by
      induction i with
      | zero => exact ih p
      | succ i rec =>
        rw [iterate_succ_apply']
        exact le_trans (by omega) (ih (by omega : 11 ≤ (climb P2 m)^[i+1] x))
    exact h x

private theorem ahead (m : ℕ) {x : ℕ} (p : 11 ≤ x) :
    2 * later (m+1) x ≤ climb P2 (m+1) x := by
  induction m generalizing x with
  | zero =>
    rw [atSucc,atZero,climb,climb]
    have h (i : ℕ) :
        2*(Standard.F square)^[i] x ≤ P2^[i+1] x := by
      induction i with
      | zero => exact initial p
      | succ i rec =>
        rw [iterate_succ_apply' (Standard.F square),iterate_succ_apply' P2]
        have hi := iterate_grows (g:=Standard.F square) (fun _ h => Standard.F_grows _ h) (by omega : 0 < x) i
        have ge : (Standard.F square)^[i] x + 1 ≤ row (P2^[i+1] x) := by unfold row; omega
        exact ((doubleSquare (by omega)).trans (squareMono.monotone ge)).trans
          (squeeze (by omega : 11 ≤ P2^[i+1] x)).1.le
    exact h x
  | succ m ih =>
    rw [atSucc,climb]
    have h (i : ℕ) :
        2*(later (m+1))^[i] x ≤ (climb P2 (m+1))^[i+1] x := by
      induction i with
      | zero => exact enough _ p
      | succ i rec =>
        rw [iterate_succ_apply' (later (m+1)),iterate_succ_apply' (climb P2 (m+1))]
        have hi := iterate_grows (laterGrow (m+1)) (by omega : 0 < x) i
        have ge : (later (m+1))^[i] x ≤ (climb P2 (m+1))^[i+1] x := by omega
        exact (Nat.mul_le_mul_left 2 ((laterMono _).monotone ge)).trans (ih (by omega))
    exact h x
private theorem slack (m : ℕ) {x : ℕ} (pos : 11 ≤ x) :
    climb P2 m x < later m (x+1) := by
  induction m generalizing x with
  | zero =>
    rw [climb,atZero]
    exact (after pos).trans (squareMono (Nat.lt_succ_self _))
  | succ m ih =>
    rw [climb,atSucc]
    have h (i : ℕ) (x : ℕ) (p : 11 ≤ x) :
        (climb P2 m)^[i] x < (later m)^[i] (x+1) := by
      induction i generalizing x with
      | zero => exact Nat.lt_succ_self _
      | succ i rec =>
        rw [iterate_succ_apply (climb P2 m),iterate_succ_apply (later m)]
        have t := enough m p
        exact (rec _ (by omega)).trans_le (((laterMono m).monotone.iterate i) (ih p))
    exact h _ _ pos

theorem reversal (m : ℕ) {x : ℕ} (lo : 11 ≤ x) :
    2 * later (m+1) x ≤ climb P2 (m+1) x ∧
      climb P2 (m+1) x < later (m+1) (x+1) :=
  ⟨ahead m lo,slack _ lo⟩

/-- There are no further ordinal candidates below the cutoff. -/
theorem decompose {a : O} (h : a < square) : ∃ k m, a = idx k m := by
  have e : square = ω * (ω:O) := by
    have eq : Order.succ (1:O) = 2 := by rw [Order.succ_eq_add_one]; norm_num
    rw [square,←eq,opow_succ,opow_one]
  have q : a / ω < (ω:O) := by
    by_contra! bad
    exact (not_le_of_gt (h.trans_eq e))
      (((isNormal_mul_right omega0_pos).monotone bad).trans (Ordinal.mul_div_le _ _))
  obtain ⟨k,hk⟩ := lt_omega0.mp q
  obtain ⟨m,hm⟩ := lt_omega0.mp (Ordinal.mod_lt a omega0_pos.ne')
  exact ⟨k,m,by rw [idx,←hk,←hm,div_add_mod]⟩

/-- Sufficient local axioms on any ordinal realization of the weight system.
Only the costs through ω² and the limit and successor equations are used. -/
structure Rules (w : O → ℕ) (g : O → ℕ → ℕ) : Prop where
  normal : ∀ k m, w (idx k m) = weight k m
  cost : w square = 6
  zero : g 0 = Nat.succ
  next : ∀ a n, g (Order.succ a) n = (g a)^[n+1] n
  choose : ∀ a, IsLimit a → a ≤ square → ∀ n,
    ∃ b, b < a ∧ w b ≤ w a + 3*(n+1) ∧
      (∀ c, c < a → w c ≤ w a + 3*(n+1) → c ≤ b) ∧ g a n = g b n

variable {w : O → ℕ} {g : O → ℕ → ℕ}

private theorem evaluate (r : Rules w g) {a : O} (lim : IsLimit a) (small : a ≤ square)
    {k m x : ℕ} (choice : Largest a (w a) x k m) : g a x = g (idx k m) x := by
  obtain ⟨b,lt,cost,greatest,val⟩ := r.choose a lim small x
  obtain ⟨i,j,rfl⟩ := decompose (lt.trans_le small)
  rw [r.normal] at cost
  have eq := le_antisymm (choice.2.2 _ _ lt cost)
    (greatest _ choice.1 (by rw [r.normal]; exact choice.2.1))
  rw [val,eq]

theorem agrees (r : Rules w g) (k m : ℕ) : g (idx k m) = P k m := by
  have step {k m : ℕ} (ih : g (idx k m) = P k m) :
      g (idx k (m+1)) = P k (m+1) := by
    have e : idx k (m+1) = Order.succ (idx k m) := by
      rw [idx,idx,Nat.cast_succ,←add_assoc,Order.succ_eq_add_one]
    funext x
    rw [e,r.next,ih,pSucc]
  induction k generalizing m with
  | zero =>
    induction m with
    | zero => simpa [idx,P,climb] using r.zero
    | succ m ih => exact step ih
  | succ k rec =>
    induction m with
    | zero =>
      funext x
      have l : IsLimit (idx (k+1) 0) := by
        rw [idx,Nat.cast_succ,mul_add,mul_one,Nat.cast_zero,add_zero]
        exact isLimit_add _ isLimit_omega0
      have c := blockChoice k x
      rw [←r.normal] at c
      rw [evaluate r l (low _ _).le c,rec,pBlock]
    | succ m ih => exact step ih

theorem agreesSquare (r : Rules w g) : g square = P2 := by
  funext x
  have l : IsLimit square := isLimit_opow_left isLimit_omega0 (by norm_num : (2:O) ≠ 0)
  have c := squareChoice x
  rw [←r.cost] at c
  rw [evaluate r l le_rfl c,agrees r,P2]

theorem agreesLater (r : Rules w g) (m : ℕ) : g (square+(m:O)) = climb P2 m := by
  induction m with
  | zero => simpa [climb] using agreesSquare r
  | succ m ih =>
    funext x
    rw [Nat.cast_succ,←add_assoc,←Order.succ_eq_add_one,r.next,ih,climb]

theorem crossings (r : Rules w g) {x : ℕ} (lo : 11 ≤ x) :
    g square x < Standard.F square x ∧
    ∀ m : ℕ, 2 * later (m+1) x ≤ g (square+((m+1:ℕ):O)) x ∧
      g (square+((m+1:ℕ):O)) x < later (m+1) (x+1) := by
  refine ⟨by rw [agreesSquare r]; exact after lo, ?_⟩
  intro m
  rw [agreesLater r]
  exact reversal m lo
#check squeeze
#print axioms blockChoice
#print axioms squareChoice
#print axioms finite
#print axioms lower
#print axioms upper
#print axioms before
#print axioms squeeze
#print axioms after
#check crossings
#print axioms agrees
#print axioms agreesSquare
#print axioms reversal
#print axioms crossings
end TreeBounds.Normalize
end
