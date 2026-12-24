import CombClock
import Compare

/-! Keep the complete run inside two registers. Use the counter and stack
length to measure progress. Each unit supports one call at ω plus the
current reserve. -/
noncomputable section
namespace TreeBounds.Diagonal
open OrdinalTrees Larger Function
open Grade (resource)

open scoped Ordinal

def jump (b : ℕ) := F (ω + (b:O)) b
def stash (x v : ℕ) := jump^[v-x] 20
def weight (s : State) := s.2 + Nat.log2 (s.2 + s.1.length)
def beginWeight (x : ℕ) := x + Nat.log2 (x+1)
def endWeight (z : ℕ) := z + Nat.log2 z
def gain (x : ℕ) := jump^[endWeight (Compare.F x) - beginWeight x + 1] 20

private theorem doubleLog {m n : ℕ} (le : m ≤ 2*n) :
    Nat.log2 m ≤ Nat.log2 n + 1 := by
  rcases Nat.eq_zero_or_pos m with rfl|pos
  · simp
  have small : m < 2^(Nat.log2 n + 1 + 1) := by
    rw [Nat.pow_succ]
    have h := Nat.lt_log2_self (n:=n)
    omega
  exact Nat.le_of_lt_succ ((Nat.log2_lt pos.ne').mpr small)

/-- Popping zero raises the counter and keeps counter plus stack length
constant. Either other move at most doubles their sum. -/
theorem stepBound {s t : State} (step : Standard.Move s t) : weight t ≤ weight s + 1 := by
  cases step with
  | zero tail n =>
    simp only [weight,List.length_cons]
    rw [show n+1+tail.length = n+(tail.length+1) by omega]
    omega
  | succ a tail n =>
    simp only [weight,List.length_cons,List.length_append,List.length_replicate]
    have := doubleLog (by omega : n+(n+tail.length) ≤ 2*(n+(tail.length+1)))
    omega
  | limit _ _ => simp [weight]


theorem level : jump = F (ω + ω) := funext fun x => (CombClock.doubleOmega_apply x).symm

theorem grows (x : ℕ) (p : 0 < x) : x < jump x := fast_grows _ _ _ p

theorem base (x v : ℕ) : 20 ≤ stash x v :=
  (iterate_mono_count grows (by decide : 0 < 20)).monotone (Nat.zero_le (v-x))

private theorem ladder {y : ℕ} (p : 0 < y) :
    Monotone (fun k : ℕ => F (ω + (k:O)) y) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [Nat.cast_succ, ← add_assoc, ← Order.succ_eq_add_one]
  exact successor_dominates _ _ p

private theorem input (k : ℕ) : Monotone (F (ω + (k:O))) := by
  induction k with
  | zero =>
    intro x y h
    simp only [Nat.cast_zero, add_zero, CombClock.omega_apply]
    rcases Nat.eq_zero_or_pos y with rfl|hy
    · obtain rfl := Nat.eq_zero_of_le_zero h
      exact le_rfl
    exact (finite_level_input x h).trans (finite_level_index hy h)
  | succ k ih =>
    intro x y h
    rw [Nat.cast_succ, ← add_assoc, ← Order.succ_eq_add_one]
    unfold F
    rw [fast_succ,fast_succ]
    rcases Nat.eq_zero_or_pos y with rfl|hy
    · obtain rfl := Nat.eq_zero_of_le_zero h
      exact le_rfl
    exact ((ih.iterate x) h).trans ((iterate_mono_count (fast_grows _ _) hy).monotone h)

theorem mono {x y : ℕ} (pos : 0 < x) (le : x ≤ y) : jump x ≤ jump y :=
  (input x le).trans (ladder (pos.trans_le le) le)

theorem pay {p b : ℕ} (hp : 1000 ≤ p) (hb : 20 ≤ b) :
    F 5 p + 1000*jump b ≤ jump (p+(b-20)) := by
  let q := p+(b-20)
  let m := F (ω + (b:O)) q
  have pq : p ≤ q := Nat.le_add_right _ _
  have bq : b+1 ≤ q := by unfold q; omega
  have qp : 0 < q := by omega
  have a : F 5 p ≤ m := by
    have a : F 5 p ≤ F (b:O) p := by
      simpa using finite_level_index (by omega : 0<p) (by omega : 5 ≤ b)
    exact (a.trans (finite_level_input b pq)).trans ((finite_level_index qp (by omega : b ≤ q)).trans (CombClock.finite_compare qp))
  have c : jump b ≤ m := input b (by omega : b ≤ q)
  have mq : q < m := fast_grows _ _ _ qp
  have d : 1024*m ≤ F (ω + (b:O)) m := by
    have h : F 2 m ≤ F (ω + (b:O)) m := by
      apply le_trans _ (CombClock.finite_compare (by omega : 0<m))
      simpa using finite_level_index (by omega : 0<m) (by omega : 2 ≤ m)
    rw [two_applied] at h
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : 10 ≤ m))).trans h
  apply le_trans _ (ladder qp bq)
  change _ ≤ F (ω + ↑(Nat.succ b)) q
  rw [Nat.cast_succ, ← add_assoc, ← Order.succ_eq_add_one]
  change _ ≤ fast paperSystem (Order.succ (ω + (b:O))) q
  rw [fast_succ]
  apply le_trans _ ((iterate_mono_count (fast_grows paperSystem (ω + (b:O))) qp).monotone
    (by omega : 2 ≤ q))
  change _ ≤ F (ω + (b:O)) m
  omega

/-- Data needed to put another clock into the same simulation. -/
structure Engine where
  call : ℕ → ℕ
  grows : ∀ n, 0 < n → n < call n
  mono : ∀ {x y}, 20 ≤ x → x ≤ y → call x ≤ call y
  pay : ∀ {p b}, 1000 ≤ p → 20 ≤ b → F 5 p + 1000*call b ≤ call (p+(b-20))
  block : ∀ (hi : Set.Iio (S 0)) (lo : Set.Iio (S 3)) {x k : ℕ}, 1000 ≤ x →
    DigitClock.FixedRegisters.coreCost hi lo + 1000*(x+10) ≤ k →
      ∃ ys : List (Tree 3), FitsFrom k ys ∧ Bad ys ∧
        (∀ u∈ys, ∃ q, Clock q ∧ u=(carrier hi lo q).physical) ∧ call x < ys.length

namespace Engine
variable (e : Engine)

def reserve (x v : ℕ) := e.call^[v-x] 20
def total (x : ℕ) := e.call^[endWeight (Compare.F x) - beginWeight x + 1] 20

private theorem floor (x v : ℕ) : 20 ≤ e.reserve x v :=
  (iterate_mono_count e.grows (by decide : 0 < 20)).monotone (Nat.zero_le (v-x))

private theorem tick {x : ℕ} {s t : State} (step : Standard.Move s t) :
    e.reserve x (weight t) ≤ e.call (e.reserve x (weight s)) := by
  have le := stepBound step
  unfold reserve
  rw [← iterate_succ_apply' e.call (weight s-x) 20]
  exact (iterate_mono_count e.grows (by decide : 0 < 20)).monotone (by omega)

private theorem segment {s : State} {x z : ℕ} (trace : Standard.Run s ([],z))
    (seen : Seen s) (t : ℕ) (paid : needed seen + 1000*(e.reserve x (weight s)-20) ≤ t) :
    ∃ xs : List (Tree 3), FitsFrom t xs ∧ Bad xs ∧ e.call (e.reserve x (endWeight z)) < xs.length ∧
      ∀ u∈xs, ∃ v, ∃ h : Seen v, stackRank v.1 ≤ stackRank s.1 ∧ encodes h u := by
  have play {v : State} (h : Seen v) {k : ℕ}
      (cost : needed h + 1000*(e.reserve x (weight v)-20) ≤ k) :
      ∃ ys, FitsFrom k ys ∧ Bad ys ∧ (∀ u∈ys, encodes h u) ∧
        e.call (resource v + (e.reserve x (weight v)-20)) < ys.length := by
    have large := (Larger.resource_valid h).1
    exact e.block (Larger.high h) (low v) (by omega) (by unfold needed at cost; omega)
  induction trace using Relation.ReflTransGen.head_induction_on generalizing t with
  | refl =>
    obtain ⟨xs, fit, bad, codes, big⟩ := play seen paid
    have hp : 1000 ≤ resource ([],z) := (Larger.resource_valid seen).1
    have bd := e.floor x (endWeight z)
    refine ⟨xs, fit, bad, lt_of_le_of_lt ?_ big, fun u h => ⟨_,seen,le_rfl,codes u h⟩⟩
    exact e.mono bd (by simp only [weight,List.length_nil,Nat.add_zero,endWeight] at *; omega)
  | @head s v step _ ih =>
    obtain ⟨xs, fit, bad, codes, big⟩ := play seen paid
    have cheap : needed (seen.tail step) < F 5 (resource s) := (Larger.lower_instruction_budget seen step).trans_lt
      (NormalizationBudget.allowance_lt_five (Larger.resource_valid seen).1)
    have space := (e.pay (Larger.resource_valid seen).1 (e.floor x (weight s))).trans big.le
    have after := e.tick (x:=x) step
    obtain ⟨ys, fit', bad', long, tail⟩ := ih (seen.tail step) (t+xs.length) (by omega)
    refine ⟨xs++ys, (fits_append ..).mpr ⟨fit,fit'⟩,
      List.pairwise_append.mpr ⟨bad,bad',?_⟩,long.trans_le (by simp),?_⟩
    · intro u hu w hw e
      obtain ⟨_,h,le,enc⟩ := tail w hw
      exact (not_le_of_gt (le.trans_lt step.decreases)) (Cascade.ordered (codes u hu) enc e)
    · intro u hu
      rcases List.mem_append.mp hu with a|a
      · exact ⟨_,seen,le_rfl,codes u a⟩
      obtain ⟨r,h,le,enc⟩ := tail u a
      exact ⟨r,h,le.trans step.decreases.le,enc⟩

theorem simulation {x k : ℕ} (pos : 0 < x)
    (fee : 410+133*x+1000*(1000+2*x+10) ≤ k) :
    ∃ xs : List (Tree 3), FitsFrom k xs ∧ Bad xs ∧ e.total x < xs.length ∧
      ∀ u∈xs, ∃ (hi : Set.Iio (S 0)) (lo : Set.Iio (S 3)) (p : T),
        Clock p ∧ u = (carrier hi lo p).physical := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have trace : Standard.Run (initial n) ([],Compare.F (n+1)) := by
    rw [Compare.F,Standard.F_endpoint]
    exact Standard.compile _ ((Standard.endpoint_entry (n+1)).lt.trans endpoint_lt_four).le _ []
  obtain ⟨xs,fit,bad,big,codes⟩ := e.segment (x:=beginWeight (n+1)) trace (.beginRun n) k
    (by simpa [initial,reserve,beginWeight,weight] using ((Larger.initial_payment n).trans fee))
  refine ⟨xs,fit,bad,?_,?_⟩
  · rw [total,iterate_succ_apply']
    exact big
  · intro u hu
    obtain ⟨v,h,_,p,c,rfl⟩ := codes u hu
    exact ⟨_,_,p,c,rfl⟩


end Engine

def original : Engine := ⟨jump,grows,fun h le => mono (by omega) le,pay,CombClock.strong⟩

theorem simulation {x k : ℕ} (pos : 0 < x)
    (fee : 410+133*x+1000*(1000+2*x+10) ≤ k) :
    ∃ xs : List (Tree 3), FitsFrom k xs ∧ Bad xs ∧ gain x < xs.length ∧
      ∀ u∈xs, ∃ (hi : Set.Iio (S 0)) (lo : Set.Iio (S 3)) (p : T),
        Clock p ∧ u = (carrier hi lo p).physical := by
  exact original.simulation pos fee

#print axioms Engine.simulation

private theorem old {x v : ℕ} : (Standard.F 6)^[v-x] 20 ≤ stash x v := by
  have eq : Standard.F 6 = F 6 := by simpa using Standard.finite_level_eq 6
  rw [eq]
  unfold stash
  generalize v-x = n
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    have h : 20 ≤ jump^[n] 20 :=
      (iterate_mono_count grows (by decide : 0<20)).monotone (Nat.zero_le n)
    have m : Monotone (F 6) := by simpa using finite_level_input 6
    apply (m ih).trans
    apply le_trans _ (CombClock.finite_compare (by omega))
    simpa using finite_level_index (by omega : 0<jump^[n] 20) (by omega : 6 ≤ jump^[n] 20)

theorem spread {u w : ℕ} (h : 20 ≤ w) (le : u ≤ F ω w) :
    (F ω)^[u] u < jump w := by
  let a := F (Order.succ ω)
  have first : F ω w ≤ a w := successor_dominates _ _ (by omega)
  have mono : Monotone a := by
    simpa only [a,Nat.cast_one,← Order.succ_eq_add_one] using input 1
  have up : w < a w := fast_grows _ _ _ (by omega)
  have second : a (a w) < F (Order.succ (Order.succ ω)) w := by
    unfold F
    rw [fast_succ]
    exact (iterate_mono_count (fast_grows paperSystem (Order.succ ω))
      (by omega : 0<w)) (by omega : 2 < w)
  have endpt : F (Order.succ (Order.succ ω)) w ≤ jump w := by
    have two : Order.succ (Order.succ (ω:O)) = ω + ((2:ℕ):O) := by
      rw [Order.succ_eq_add_one, Order.succ_eq_add_one, add_assoc]
      norm_num
    rw [two]
    exact ladder (by omega) (by omega : 2 ≤ w)
  have hu : (F ω)^[u] u = a u := (fast_succ _ _ _).symm
  rw [hu]
  exact (mono (le.trans first)).trans_lt (second.trans_le endpt)

private theorem basicGap (x : ℕ) :
    (F ω)^[Compare.gain x] (Compare.gain x) < jump^[Compare.F x - x + 1] 20 := by
  rw [iterate_succ_apply']
  apply spread (base x (Compare.F x))
  · rw [CombClock.omega_apply, Compare.gain,iterate_succ_apply']
    have eq : Standard.F 6 = F 6 := by simpa using Standard.finite_level_eq 6
    rw [eq]
    have m : Monotone (F 6) := by simpa using finite_level_input 6
    have h := base x (Compare.F x)
    have e := old (x:=x) (v:=Compare.F x)
    rw [eq] at e
    apply (m e).trans
    simpa using finite_level_index (by omega : 0<stash x (Compare.F x))
      (by omega : 6 ≤ stash x (Compare.F x))

theorem gap (x : ℕ) :
    (F ω)^[Compare.gain x] (Compare.gain x) < gain x := by
  apply (basicGap x).trans_le
  apply (iterate_mono_count grows (by decide : 0 < 20)).monotone
  unfold endWeight beginWeight
  rcases Nat.eq_zero_or_pos x with rfl|pos
  · simp [show Nat.log2 1 = 0 by simpa using (Nat.log2_two_pow (n:=0))]
  have grow : x < Compare.F x := Standard.F_grows _ pos
  have l : Nat.log2 (x+1) ≤ Nat.log2 (Compare.F x) :=
    (Nat.le_log2 (by omega : Compare.F x ≠ 0)).mpr ((Nat.log2_self_le (by omega : x+1 ≠ 0)).trans grow)
  omega

#print axioms stepBound
theorem strict (x : ℕ) : Compare.gain x < gain x := by
  have h := gap x
  rcases Nat.eq_zero_or_pos (Compare.gain x) with e | pos
  · rw [e,iterate_zero,id_eq] at h
    rw [e]
    exact h
  exact (Nat.le_of_add_right_le (iterate_grows (fast_grows paperSystem ω) pos _)).trans_lt h

#print axioms gap
#print axioms strict
#print axioms simulation
#print axioms pay
end TreeBounds.Diagonal
end
