import TreeThree.BoostNextScheme

/-! Replaying the preceding level on the side of a new marker pays
for the next block at this level. The height has no fixed ceiling. -/
namespace TreeThree.BoostNext
open TreeResearch GlobalExchange Small GoucherRuns
open SafeGrowth (Low liftLow iterSteps last)
open DGoal (Safe)
open MarkerGrowth (iterate)

variable {n h x k t m : Nat}

def Pays (n h : Nat) := ∀ x, cost h * pay n h x + 1 ≤ peak (8+cost h*(x+1)) (stage h)

def Can (n h : Nat) := ∀ {m t}, 0 < m → m ≤ peak t (stage h) →
  power n h m ≤ peak (t+cost h) (stage h)

theorem next (lo : 20 ≤ n) (paid : Pays n h) : Can n (h+1) := by
  intro m t pos has
  have scheme : Scheme (stage (h+1)) (stage h) (box h) (price h)
      (fun x => 8+cost h*(x+1)) (pay n h) := by
    refine ⟨fee,good,order,?_⟩
    intro x
    have bound := paid x
    have := Nat.mul_le_mul_right (pay n h x) (minCost h)
    rw [Nat.mul_succ (cost h) (pay n h x)]
    have lower : cost h ≤ cost h*(x+1) := Nat.le_mul_of_pos_right (cost h) (Nat.succ_pos x)
    omega
  have cap := scheme.step (up lo h) pos has
  rw [show t+price h+(8+cost h*(0+1))=t+cost (h+1) by rw [advance,Nat.mul_one]; omega] at cap
  rw [step]
  exact cap

theorem times (lo : 20 ≤ n) (can : Can n h) (start : 20 ≤ m)
    (has : m ≤ peak t (stage h)) (d : Nat) :
    iterate (power n h) d m ≤ peak (t+cost h*d) (stage h) := by
  induction d with
  | zero => simpa [iterate] using has
  | succ d ih =>
    have big := gainSteps (sound lo h).1 start d
    rw [last,Nat.mul_succ,← Nat.add_assoc]
    exact can (by omega) ih

theorem start (h : Nat) (base : n ≤ peak 8 Low) : n ≤ peak 8 (stage h) := by
  obtain ⟨xs,ok,all,len⟩ := (peakSpec 8 Low).1
  exact base.trans (len.ge.trans ((peakSpec 8 (stage h)).2 xs ok (fun X m =>
    increase (Nat.zero_le h) (all X m))))

theorem can (lo : 20 ≤ n) (base : n ≤ peak 8 Low) (h : Nat) : Can n h := by
  induction h with
  | zero => exact fun pos has => liftLow pos has
  | succ h ih =>
    apply next lo
    intro x
    have capacity := times lo ih lo (start h base) (x+1)
    rw [last] at capacity
    have large := high (sound lo h).1 lo x
    exact ((sound lo h).1 (pay n h x) (by omega)).trans capacity

theorem replay (lo : 20 ≤ n) (base : n ≤ peak 8 Low) (h d : Nat) :
    iterate (power n h) d n ≤ peak (8+cost h*d) (stage h) :=
  times lo (can lo base h) lo (start h base) d

theorem finish (has : m ≤ peak t (stage h)) : m ≤ peak t Safe := by
  obtain ⟨xs,ok,all,len⟩ := (peakSpec t (stage h)).1
  exact has.trans (len.ge.trans ((peakSpec t Safe).2 xs ok (fun X m => safe (all X m))))

#print axioms can
#print axioms replay
end TreeThree.BoostNext
