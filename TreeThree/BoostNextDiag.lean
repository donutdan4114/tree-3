import TreeThree.BoostNextTop

/-! At input x a pair of level x replays buys the next side game
at level J_x(n). This leaves a fixed starting cost, independent of x. -/
namespace TreeThree.BoostNext
open SafeGrowth (Low gain gainWeak last iterSteps)
open GoucherRuns (weak iterGrow)
open GlobalExchange
open MarkerGrowth (iterate)

noncomputable def diag (n h : Nat) := power n h n
noncomputable def jump (n m : Nat) := iterate (diag n) m 0

variable {n i h x m a b : Nat}

theorem taller (lo : 20 ≤ n) (k : 20 ≤ x) (le : i ≤ h) :
    power n i x ≤ power n h x := by
  induction h,le using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ h _ ih =>
    obtain ⟨s,mon⟩ := sound lo h
    exact ih.trans ((forward s k (by decide : 1 ≤ 18)).trans (many s mon lo (by omega)))

theorem dominant (lo : 20 ≤ n) (x : Nat) : pay n 1 x ≤ diag n x := by
  cases x with
  | zero =>
    change n ≤ power n 0 n
    exact (SafeGrowth.rise _).le
  | succ x =>
    induction x with
    | zero => rfl
    | succ x ih =>
      obtain ⟨s,mon⟩ := sound lo (x+1)
      have big := gainSteps s lo 1
      change n + 20*1 ≤ diag n (x+1) at big
      have a := (sound lo 1).2 ih
      have b := taller lo (show 20 ≤ diag n (x+1) by omega) (show 1≤x+1 by omega)
      have d := (forward s lo (by decide : 2 ≤ 18)).trans (many s mon lo (by omega))
      unfold pay
      rw [last]
      exact a.trans (b.trans d)

theorem diagUp (lo : 20 ≤ n) (x : Nat) : x < diag n x :=
  (up lo 1 x).trans_le (dominant lo x)

theorem diagBig (lo : 20 ≤ n) (x : Nat) : x+20 ≤ diag n x :=
  (high (sound lo 1).1 lo _).trans (dominant lo x)

theorem bigger (lo : 20 ≤ n) (x : Nat) : power n 2 x ≤ jump n x := by
  rw [step,jump]
  induction x with
  | zero => exact Nat.le_refl _
  | succ x ih =>
    rw [last,last (diag n)]
    exact (forward (sound lo 1).1 lo ih).trans (dominant lo _)

theorem compare (lo : 20 ≤ n) (d : Nat) :
    iterate (SafeGrowth.jump n) (18*d) n ≤ iterate (jump n) d n := by
  rw [← one n]
  apply (scale lo lo 1 d).trans
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [last,last (jump n)]
    exact ((sound lo 2).2 ih).trans (bigger lo _)

theorem highLevel (lo : 20 ≤ n) (le : a < m) : diag n a ≤ jump n m := by
  have enough : a ≤ iterate (diag n) a 0 := by
    have := iterGrow (diag n) (diagUp lo) a 0
    omega
  have t := taller lo lo enough
  have h := iterSteps (x:=0) (diagUp lo) (show a+1 ≤ m from le)
  rw [last] at h
  exact t.trans h

theorem sufficient (lo : 20 ≤ x) : 2 * cost x + 1 ≤ weak x := by
  have a := Nat.mul_le_mul_right x lo
  have b := Nat.mul_le_mul_right (x*x) lo
  have c := Nat.mul_le_mul_right (x*(x*x)) lo
  have d := FanGuard.quartic lo
  unfold cost
  rw [Nat.mul_assoc]
  omega

theorem paid (lo : 20 ≤ n) (base : n ≤ peak 8 Low) (x : Nat) :
    2 * cost (diag n x) + 1 ≤ peak (8+2*cost x) Clear := by
  have l := diagBig lo x
  have cap := (sufficient (show 20 ≤ diag n x by omega)).trans
    (gainWeak (diag n x) (by omega))
  have h := replay lo base x 2
  rw [Nat.mul_comm (cost x)] at h
  have p : power n x (diag n x) ≤ peak (8+2*cost x) (stage x) := h
  obtain ⟨ys,ok,all,len⟩ := (peakSpec (8+2*cost x) (stage x)).1
  have wide := (peakSpec (8+2*cost x) Clear).2 ys ok (fun T m => clear (all T m))
  have top := taller lo (show 20 ≤ diag n x by omega) (Nat.zero_le x)
  exact cap.trans (top.trans (p.trans (len.ge.trans wide)))

#print axioms compare
#print axioms highLevel
#print axioms paid
end TreeThree.BoostNext
