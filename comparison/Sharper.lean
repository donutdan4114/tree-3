import Linked

/-!
A smaller outer ordinal in the structural upper estimate.

At most two initial high-coordinate resets can precede the first small
high index. A low block already pays for the following reset. Four
calls at S₃ therefore suffice to bound both the spelling length and
access budget of that index. We give a uniform estimate across all sufficiently
large arguments, without assuming monotonicity in the argument or in
the ordinal.
-/
noncomputable section
namespace TreeBounds.Sharper
open Ordinal Function StandardTransfer
open scoped Ordinal

def ticks (k : ℕ) := call Standard.system k
def time := Standard.F index 3
def threshold := ticks 4
def cut := M index threshold
def high := Standard.F cut time

private theorem estimates : SequenceEstimates Standard.system :=
  concrete_estimates normalAccess

theorem ticksStep (k : ℕ) : ticks (k+1) = Standard.F (S 3) (ticks k) :=
  iterate_succ_apply' _ _ _

theorem ticksMono : StrictMono ticks :=
  iterate_mono_count (Standard.F_grows (S 3) (n:=·)) (by decide : 0 < 3)

private theorem first : 8192 ≤ ticks 1 := by
  have f : F 3 3 ≤ ticks 1 := finite_bound estimates (by decide : 0 < 3)
    ((nat_lt_omega0 _).trans (omega_lt_S 3)).le (S_strict.monotone (by decide))
  apply le_trans _ f
  rw [ResidualBudget.third]
  have a : F 2 (F 2 3) ≤ (F 2)^[3] 3 :=
    (iterate_mono_count (fast_grows paperSystem 2) (by decide : 0<3)).monotone
      (by decide : 2 ≤ 3)
  exact le_trans (by rw [two_applied 3, two_applied]; decide) a

private theorem pay {k x : ℕ} (kx : k ≤ x) (pos : 0 < x) :
    F (k:O) x ≤ Standard.F (S 3) x :=
  (finite_level_index pos kx).trans
    (finite_bound estimates pos ((nat_lt_omega0 _).trans (omega_lt_S 3)).le
      (S_strict.monotone (by decide)))

private theorem reserve {i x : ℕ} (room : max 8192 (i+32) ≤ x) :
    budget i ≤ Standard.F (S 3) x :=
  (finite_level_input 7 room).trans (pay (by omega) (by omega))

private theorem money (i : ℕ) : G i ≤ budget i :=
  finite_level_index (by omega : 0 < max 8192 (i+32)) (by decide : 6 ≤ 7)

theorem floor : 8192 ≤ threshold :=
  first.trans (ticksMono.monotone (by decide : 1 ≤ 4))

theorem enough : threshold ≤ time :=
  (ticksMono.monotone (by decide : 4 ≤ 6)).trans structural_six_calls

private theorem finance {n : ℕ} (big : 32 ≤ n) : accessCost (n+4) ≤ F 3 n := by
  have boost {x : ℕ} (hx : 4 ≤ x) : 8*x ≤ F 2 x := by
    rw [two_applied, Nat.mul_comm x]
    exact Nat.mul_le_mul_right _ ((by decide : 8 ≤ 2^4).trans
      (Nat.pow_le_pow_right (by decide) hx))
  have h1 := boost (show 4 ≤ n by omega)
  have h2 := boost (show 4 ≤ F 2 n by omega)
  have h3 := boost (show 4 ≤ F 2 (F 2 n) by omega)
  have h4 := boost (show 4 ≤ F 2 (F 2 (F 2 n)) by omega)
  have step {x j : ℕ} (p : 0<x) (h : j ≤ x) : 2^j ≤ F 2 x :=
    (Nat.pow_le_pow_right (by decide) h).trans (ResidualBudget.exp_le_two p)
  have a := step (by omega : 0<F 2 n) (by omega : 4*(n+4)+4 ≤ F 2 n)
  have b := step (by omega : 0<F 2 (F 2 n)) a
  have cover : F 2 (F 2 (F 2 (F 2 n))) ≤ F 3 n := by
    rw [ResidualBudget.third]
    exact (iterate_mono_count (fast_grows paperSystem 2) (by omega : 0<n)).monotone
      (by omega : 4 ≤ n)
  unfold accessCost
  omega

theorem room : accessCost (threshold+4) ≤ time := by
  have ge := floor
  have hi : F 3 threshold ≤ ticks 5 := by
    simpa using pay (k:=3) (x:=threshold) (by omega) (by omega)
  exact (finance (by omega)).trans (hi.trans
    ((ticksMono.monotone (by decide : 5 ≤ 6)).trans structural_six_calls))

private theorem lim : IsLimit index := isLimit_add _ (S_limit 0)

theorem smaller : cut < index := M_lt lim.pos _

private theorem overhead (i : ℕ) : accessCost (G i+4) ≤ budget i := by
  let n := max 8192 (i+32)
  have big := G_covers i
  have three : F 3 (G i) ≤ F 6 (G i) := by
    simpa using finite_level_index (x:=G i) (by omega) (by decide : 3 ≤ 6)
  refine (finance (by omega)).trans (three.trans ?_)
  change F 6 (F 6 n) ≤ fast paperSystem 7 n
  rw [show (7:O) = Order.succ 6 by norm_num [Order.succ_eq_add_one], fast_succ]
  have hn : 2 ≤ n := by unfold n; omega
  exact (iterate_mono_count (fast_grows paperSystem 6)
    (by omega : 0<n)).monotone hn

private theorem descend {a b : O} {i x : ℕ} (small : b ≤ a) (upper : a ≤ S 4)
    (name : SpellsForest (G i) [b]) (cash : budget i ≤ x) :
    Reaches Standard.system x a b := by
  have raw := name.weaken (Nat.le_add_right (G i) 4)
  exact Standard.Access.reaches_form upper
    (Grade.forest_grade (by decide : 2≤2) raw b (.head _))
    ((raw_threshold _).trans ((overhead i).trans cash)) small

private theorem next {i x : ℕ} {a : O} (cash : budget i ≤ x) (lo : S 0 < a)
    (hi : a ≤ S 4) : budget (i+1) ≤ Standard.F a x := by
  have g := (G_covers i).trans_le ((money i).trans cash)
  have p : 0 < x := by omega
  have hi7 := (finite_level_input 7 (show max 8192 (i+1+32) ≤ x by omega)).trans
    (finite_level_index p (by omega : 7 ≤ x))
  exact hi7.trans (finite_bound estimates p
    ((nat_lt_omega0 x).trans ((omega_lt_S 0).trans lo)).le hi)

/-- Low-block induction with a stronger postcondition. Its final call
pays the next move as well. The lower bound on a is needed at length zero. -/
theorem prepaid {i x d : ℕ} {a : O} (seg : LowRun i a d) (cash : budget i ≤ x)
    (lo : S 0 < a) (hi : a ≤ S 4) :
    budget (i+d+1) ≤ Standard.F a x := by
  induction seg generalizing x with
  | nil => exact next cash lo hi
  | @cons i a b d low drop name _ ih =>
    have upper := ((Order.lt_succ b).trans drop).le.trans hi
    have funds := next cash low upper
    have run := ih funds low upper
    have big := (G_covers i).trans_le ((money i).trans cash)
    have access := descend drop.le hi name cash
    rw [show i+(d+1)+1=i+1+d+1 by omega]
    exact run.trans (low_block_payment _ (by omega) access)

theorem initial {k i : ℕ} (tr : InitialSegments k i) :
    budget i ≤ ticks (2+k) := by
  induction tr with
  | start => exact reserve first
  | more _ seg ih =>
    rw [← Nat.add_assoc, ticksStep]
    exact prepaid seg ih (S_strict (by decide)) (S_strict.monotone (by decide))

theorem below {b : O} {n : ℕ} (small : b < index)
    (name : SpellsForest n [b]) (len : n ≤ threshold) : b ≤ cut :=
  Finset.le_sup (f:=id) (s:=((values threshold).filter (· < index)))
    (Finset.mem_filter.mpr ⟨(mem_values _ _).2 (name.weaken len), small⟩)

/-- Any trace fits within every funded member of this interval of indices. -/
theorem trace {n x : ℕ} {a : O} (cert : UpperTrace n)
    (ha : cut ≤ a) (small : a ≤ index) (hx : threshold ≤ x) :
    n < Standard.F a x := by
  have big := floor.trans hx
  have hi := Standard.F_grows a (by omega : 0 < x)
  cases cert with
  | early h => omega
  | @highFinish p k i d hp hk tr seg =>
    have r := initial tr
    have ix := (G_covers i).trans_le ((money i).trans r)
    have finish := (payLow estimates seg (S_strict.monotone (by decide)) r).1
    have step : ticks (2+k+1) ≤ x :=
      (ticksMono.monotone (by omega : 2+k+1 ≤ 4)).trans hx
    rw [ticksStep] at step
    have last := finish.trans_le step
    omega
  | @smallFinish p k i m h hp hk tr hh name seg =>
    have pay : budget i ≤ threshold :=
      (initial tr).trans (ticksMono.monotone (by omega : 2+k ≤ 4))
    have fund := (money i).trans pay
    have prefixLen := (G_covers i).trans_le (fund.trans hx)
    have path := descend ((below (J_small hh) name fund).trans ha)
      (small.trans endpoint_lt_four.le) name (pay.trans hx)
    have bound : x+m < Standard.F a x :=
      (payHigh estimates seg hh (pay.trans hx)).trans_le (compare_reaches (by omega) path)
    omega

theorem family {a : O} {x : ℕ} (ha : cut ≤ a) (small : a ≤ index)
    (hx : threshold ≤ x) : TREE 3 < Standard.F a x :=
  trace (PhysicalUpper.trace_of_play _ (TREE_spec 3).1) ha small hx

theorem upper : TREE 3 < high := family le_rfl smaller.le enough

theorem native : FriedmanOrderBridge.TREE 3 < high := by
  rw [← Linked.colours]
  exact upper

theorem short : TREE 3 < Standard.F cut threshold := family le_rfl smaller.le le_rfl

private theorem endPos : 8192 ≤ time := floor.trans enough

theorem highGreater : time < high :=
  Standard.F_grows _ (lt_of_lt_of_le (by decide) endPos)

theorem second : Standard.F (Order.succ (Order.succ cut)) time ≤ Compare.F time := by
  have pos : 0 < threshold := lt_of_lt_of_le (by decide : 0 < 8192) floor
  have spell : SpellsForest threshold [cut] := max_spells _ pos
  have raw := spell.successor.successor
  exact Standard.Access.compare_form endpoint_lt_four.le
    (Grade.forest_grade (by decide : 2≤2) raw _ (.head _))
    ((raw_threshold _).trans room) (lim.succ_lt (lim.succ_lt smaller)).le

private theorem gain {a : O} {t : ℕ} (ht : 2 ≤ t) :
    (Standard.F a)^[Standard.F (Order.succ a) t] (Standard.F a t)
      < Standard.F (Order.succ (Order.succ a)) t := by
  let f := Standard.F a
  let b := Standard.F (Order.succ a) t
  have repeated (r : ℕ) : Standard.F (Order.succ a) r = f^[r] r := fast_succ _ _ _
  have two : Standard.F (Order.succ a) b ≤ Standard.F (Order.succ (Order.succ a)) t :=
    low_block_payment _ ht (Relation.ReflTransGen.refl)
  apply lt_of_lt_of_le _ two
  rw [repeated b]
  have count := iterate_mono_count (fast_grows Standard.system a) (by omega : 0<t)
  have ad : f^[b+1] t < f^[b+t] t :=
    count (by omega : b+1 < b+t)
  rw [iterate_add_apply f b 1,iterate_add_apply f b t,←repeated] at ad
  exact ad

theorem spread :
    (Standard.F cut)^[Standard.F (Order.succ cut) time] high < Compare.F time :=
  (gain (a:=cut) (by have := endPos; omega : 2 ≤ time)).trans_le second

theorem gap : (Standard.F cut)^[high] high < Compare.F time := by
  have p : 0 < time := by have := endPos; omega
  have up : high ≤ Standard.F (Order.succ cut) time := successor_dominates _ _ p
  exact ((iterate_mono_count (fast_grows Standard.system cut)
    (p.trans highGreater)).monotone up).trans_lt spread

theorem strict : high < Compare.F time :=
  (Nat.le_of_add_right_le (iterate_grows (fast_grows Standard.system cut)
    ((show 0 < time by have := endPos; omega).trans highGreater) high)).trans_lt gap

theorem comparison :
    FriedmanOrderBridge.TREE 3 < high ∧ high < Compare.F (Compare.F 3) ∧
    (Standard.F cut)^[high] high < Compare.F (Compare.F 3) :=
  ⟨native,strict,gap⟩

#check family
#check comparison
#print axioms prepaid
#print axioms family
#print axioms short
#print axioms comparison
#print axioms upper
#print axioms spread
end TreeBounds.Sharper
end
