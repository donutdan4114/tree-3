import Square

/-! Limit steps and the order properties used by the cubic clock. -/
noncomputable section
namespace TreeBounds.Cube
open Rose OrdinalTrees DigitClock CombClock NestedClock
open scoped Ordinal

open Ordinal

def idx (m n i : ℕ) : O := (ω:O)^(2:O) * (m:O) + ω * (n:O) + (i:O)
def target : O := (ω:O)^(3:O)
def call := F target

theorem step (m n i : ℕ) : idx m n (i+1) = Order.succ (idx m n i) := by
  unfold idx
  rw [Nat.cast_succ i,←add_assoc,Order.succ_eq_add_one]

private theorem omegaSmall : (ω:O) < gamma := by
  have h : (1:O) < gamma := by simpa using gamma_limit.succ_lt gamma_pos
  have eq : (ω:O) ^ gamma = gamma := d_epsilon 1 zero_lt_one
  simpa [eq] using (isNormal_opow one_lt_omega0).strictMono h

private theorem closed : Principal (·+·) gamma := by
  have eq : (ω:O) ^ gamma = gamma := d_epsilon 1 zero_lt_one
  simpa only [eq] using principal_add_omega0_opow gamma

private theorem finiteSmall (n : ℕ) : (ω:O)*(n:O) < gamma := by
  induction n with
  | zero => simpa using gamma_pos
  | succ n ih => rw [Nat.cast_succ,mul_add,mul_one]; exact closed ih omegaSmall


private theorem powSmall {e : O} (h : e < gamma) : (ω:O)^e < gamma := by
  have eq : (ω:O)^gamma = gamma := d_epsilon 1 zero_lt_one
  simpa only [eq] using (isNormal_opow one_lt_omega0).strictMono h

private theorem real (n : ℕ) : (n:O) < gamma := (nat_lt_omega0 n).trans omegaSmall

private theorem takeStep {a b k : O} {x : ℕ} (h : LowEntry x (ω^a) b)
    (lim : IsLimit (ω^a)) (small : (ω:O)^a*k+ω^a < gamma) :
    F ((ω:O)^a*k+ω^a) x = F ((ω:O)^a*k+b) x := by
  have le : LowEntry x ((ω:O)^a*k+ω^a) ((ω:O)^a*k+b) := by
    rcases eq_or_ne k 0 with rfl|p
    · simpa using h
    exact LowEntry.sum (bot_lt_iff_ne_bot.mpr p) lim h
  have sel := Entry.low (isLimit_add _ lim) small le
  unfold F
  rw [fast_limit paperSystem sel.isLimit,paper_agrees sel]

private theorem sqSmall : (ω:O)^(2:O) < gamma := powSmall (by simpa using real 2)

private theorem sqs (m : ℕ) : (ω:O)^(2:O)*(m:O) < gamma := by
  induction m with
  | zero => simpa using gamma_pos
  | succ m ih => rw [Nat.cast_succ,mul_add,mul_one]; exact closed ih sqSmall

private theorem factor (m n : ℕ) :
    (ω:O)*(ω*(m:O)+(n:O)) = (ω:O)^(2:O)*(m:O)+ω*(n:O) := by
  have sq : (ω:O)^(2:O) = ω*ω := by
    have h : (2:O) = Order.succ 1 := by rw [Order.succ_eq_add_one]; norm_num
    rw [h,opow_succ,opow_one]
  rw [sq,mul_add,mul_assoc]

theorem one (m n x : ℕ) : F (idx m (n+1) 0) x = F (idx m n x) x := by
  have single : LowEntry x (ω^(1:O)) (x:O) := by
    simpa using (LowEntry.powerSucc (n:=x) 0 (by simpa using (one_lt_omega0 : (1:O)<ω)))
  have h := takeStep (k:=ω*(m:O)+(n:O)) single (by simpa using (isLimit_omega0 : IsLimit (ω:O)))
    (by rw [opow_one,factor]; exact closed (closed (sqs m) (finiteSmall n)) omegaSmall)
  rw [opow_one,factor] at h
  unfold idx
  rw [Nat.cast_succ,mul_add,mul_one,Nat.cast_zero,add_zero,←add_assoc]
  exact h

theorem two (m x : ℕ) : F (idx (m+1) 0 0) x = F (idx m x 0) x := by
  have eq : Order.succ (1:O) = 2 := by rw [Order.succ_eq_add_one]; norm_num
  have lt : (2:O) < ω^(2:O) := by
    have h : (ω:O) < ω^(2:O) := by
      simpa using (isNormal_opow one_lt_omega0).strictMono (show (1:O)<2 by norm_num)
    exact lt_trans (by simpa using (nat_lt_omega0 2 : ((2:ℕ):O) < ω)) h
  have single : LowEntry x (ω^(2:O)) (ω*(x:O)) := by
    simpa only [eq,opow_one] using (LowEntry.powerSucc (n:=x) 1 (by rwa [eq]))
  have h := takeStep (k:=(m:O)) single (isLimit_opow_left isLimit_omega0 (by norm_num))
    (closed (sqs m) sqSmall)
  unfold idx
  rw [Nat.cast_succ,mul_add,mul_one]
  simpa using h

theorem entry (x : ℕ) : call x = F (idx x 0 0) x := by
  have eq : Order.succ (2:O) = 3 := by rw [Order.succ_eq_add_one]; norm_num
  have lt : (3:O) < ω^(3:O) := by
    have h : (ω:O) < ω^(3:O) := by
      simpa using (isNormal_opow one_lt_omega0).strictMono (show (1:O)<3 by norm_num)
    exact lt_trans (by simpa using (nat_lt_omega0 3 : ((3:ℕ):O) < ω)) h
  have single : LowEntry x (ω^(3:O)) (ω^(2:O)*(x:O)) := by
    simpa only [eq] using (LowEntry.powerSucc (n:=x) 2 (by rwa [eq]))
  have sel := Entry.low (isLimit_opow_left isLimit_omega0 (by norm_num : (3:O) ≠ 0))
    (powSmall (by simpa using real 3)) single
  unfold call target F
  rw [fast_limit paperSystem sel.isLimit,paper_agrees sel]
  simp [idx]

open Function

theorem digit (m n : ℕ) {x : ℕ} (p : 0 < x) :
    Monotone (fun i => F (idx m n i) x) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [step]
  exact successor_dominates _ _ p

theorem more (m n : ℕ) {x : ℕ} (p : 1 < x) :
    F (idx m n 0) x < F (idx m (n+1) 0) x := by
  rw [one]
  apply lt_of_lt_of_le _ (digit m n (by omega : 0 < x) p.le)
  change _ < F (idx m n (0+1)) x
  rw [step]
  unfold F
  rw [fast_succ]
  simpa using (iterate_mono_count (fast_grows paperSystem (idx m n 0)) (by omega : 0 < x)) p

theorem block (m : ℕ) {x : ℕ} (p : 0 < x) : Monotone (fun n => F (idx m n 0) x) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [one]
  exact digit m n p (Nat.zero_le _)

theorem stack {x : ℕ} (p : 1 < x) : StrictMono (fun m => F (idx m 0 0) x) := by
  apply strictMono_nat_of_lt_succ
  intro m
  rw [two]
  exact (more m 0 p).trans_le (block m (by omega : 0 < x) (by omega : 1 ≤ x))

private theorem rise {a : O} (h : Monotone (F a)) : Monotone (F (Order.succ a)) := by
  intro x y le
  unfold F
  rw [fast_succ,fast_succ]
  rcases Nat.eq_zero_or_pos y with rfl|pos
  · obtain rfl := Nat.eq_zero_of_le_zero le
    exact le_rfl
  exact ((h.iterate x) le).trans ((iterate_mono_count (fast_grows _ _) pos).monotone le)


theorem input (m n i : ℕ) : Monotone (F (idx m n i)) := by
  induction m generalizing n i with
  | zero =>
    induction n generalizing i with
    | zero =>
      simpa [idx] using finite_level_input i
    | succ n rec =>
      induction i with
      | zero =>
        intro x y h
        rw [one,one]
        rcases Nat.eq_zero_or_pos y with rfl|hy
        · obtain rfl := Nat.eq_zero_of_le_zero h
          exact le_rfl
        exact (rec x h).trans (digit 0 n hy h)
      | succ i ih => rw [step]; exact rise ih
  | succ m ih =>
    induction n generalizing i with
    | zero =>
      induction i with
      | zero =>
        intro x y h
        rw [two,two]
        rcases Nat.eq_zero_or_pos y with rfl|hy
        · obtain rfl := Nat.eq_zero_of_le_zero h
          exact le_rfl
        exact (ih x 0 h).trans (block m hy h)
      | succ i prev => rw [step]; exact rise prev
    | succ n rec =>
      induction i with
      | zero =>
        intro x y h
        rw [one,one]
        rcases Nat.eq_zero_or_pos y with rfl|hy
        · obtain rfl := Nat.eq_zero_of_le_zero h
          exact le_rfl
        exact (rec x h).trans (digit (m+1) n hy h)
      | succ i prev => rw [step]; exact rise prev

theorem mono {x y : ℕ} (h : 2 ≤ x) (le : x ≤ y) : call x ≤ call y := by
  rw [entry,entry]
  exact (input x 0 0 le).trans ((stack (by omega : 1 < y)).monotone le)

theorem faster {x : ℕ} (h : 2 ≤ x) : Square.call x < call x := by
  rw [entry]
  have eq : idx 1 0 0 = (ω:O)^(2:O) := by simp [idx]
  rw [Square.call,← eq]
  exact stack (by omega : 1 < x) (by omega : 1 < x)

#print axioms entry
#print axioms faster
#print axioms input
end TreeBounds.Cube
end
