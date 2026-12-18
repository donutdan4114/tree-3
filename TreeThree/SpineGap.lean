import TreeThree.SpineBound

/-! Quantify the gap without a numerical evaluation of the weak tree function.
Here the tower of height zero is 1, so the argument counts the twos exactly. -/
namespace TreeThree.Spine
open TreeResearch GlobalExchange GoucherRuns
open MarkerGrowth (iterate)
open FriedmanOrderBridge (TREE)

def twos : Nat → Nat
  | 0 => 1
  | k+1 => 2 ^ twos k

noncomputable def prior := max (D 2 (D 1 (weak 8)))
  (Surplus.S + 20 + weak (Surplus.S + 20))

theorem weakExp (x : Nat) (hx : 3 ≤ x) : 2^x ≤ weak x := by
  obtain ⟨xs,ok,_,len⟩ := Layers.blocks 0 (Layers.top (x+1)+1) (x+1)
  have cap := (peakSpec (x+1) (fun _ : Tree 1 => True)).2 _ ok (fun _ _ => trivial)
  rw [List.length_map] at cap
  have low := MarkerGrowth.closePow (t:=x+1) (by omega)
  rw [Cascade.close,Nat.pow_succ] at low
  have big : x < 2^x := Nat.lt_two_pow_self
  unfold weak
  omega

theorem taller (x : Nat) : x < twos x := by
  induction x with
  | zero => exact Nat.zero_lt_one
  | succ x ih =>
    rw [twos]
    exact Nat.lt_of_le_of_lt ih Nat.lt_two_pow_self

private theorem endStep (g : Nat → Nat) (n x : Nat) :
    iterate g (n+1) x = g (iterate g n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (g x)

theorem towerBelow (x : Nat) (hx : 3 ≤ x) : twos x ≤ D 1 x := by
  suffices ∀ k, twos k ≤ iterate weak k x from this x
  intro k
  induction k with
  | zero => change 1 ≤ x; omega
  | succ k ih =>
    have room := iterGrow weak weakGrow k x
    rw [twos,endStep]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) ih).trans (weakExp _ (by omega))

theorem repeated (x : Nat) (hx : 3 ≤ x) : iterate twos x x ≤ D 2 x := by
  suffices ∀ k, iterate twos k x ≤ iterate (D 1) k x from this x
  intro k
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have room := iterGrow twos taller k x
    rw [endStep,endStep (D 1)]
    exact (towerBelow _ (by omega)).trans (mono 1 ih)

private theorem twoSteps : H (H N) ≤ rounds := by
  suffices ∀ k x, x ≤ iterate H k x from this N (H (H N))
  intro k x
  induction k generalizing x with
  | zero => exact Nat.le_refl _
  | succ k ih => exact (grows x x).trans (ih (H x))

/-- Only the second of the N+2 diagonal steps is needed for the comparison. -/
theorem gap :
    prior < twos prior ∧ twos prior < iterate twos prior prior ∧
    iterate twos prior prior ≤ H (H N) ∧ H (H N) ≤ rounds ∧
    rounds < count + weak count ∧ count + weak count ≤ TREE 3 := by
  obtain ⟨s,d,_,finalStep,limit⟩ := comparison
  have old : prior < H N := by unfold prior; omega
  have size : 3 ≤ prior := by unfold prior; omega
  have extra : twos prior < iterate twos prior prior := by
    obtain ⟨k,hk⟩ : ∃ k, prior = k+1 := ⟨prior-1, by omega⟩
    have start := iterGrow twos taller k (twos prior)
    have eq : iterate twos prior prior = iterate twos k (twos prior) := by
      conv => lhs; arg 2; rw [hk]
      rfl
    rw [eq]
    omega
  have le := (repeated prior size).trans (mono 2 old.le)
  have height : D 2 (H N) ≤ H (H N) := level (by omega) (by omega)
  exact ⟨taller prior, extra, le.trans height, twoSteps, finalStep, limit⟩

private theorem expBelow {n : Nat} (h : 1 ≤ n) : 2^n ≤ twos n := by
  cases n with
  | zero => contradiction
  | succ k =>
    rw [twos]
    exact Nat.pow_le_pow_right (by decide) (taller k)

/-- Starting at the earlier score, double it once per guaranteed move. -/
theorem doubling {n : Nat} (hn : 2 ≤ n) : n * 2^n < iterate twos n n := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
  have lin : 2*(k+2) ≤ 2^(k+2) := by
    have aux : k+1 < 2^(k+1) := Nat.lt_two_pow_self
    rw [show k+2=k+1+1 by omega, Nat.pow_succ]
    omega
  have low : (k+2)+(k+2) ≤ twos (k+2) :=
    Nat.le_trans (by omega) (expBelow (n:=k+2) (by omega))
  calc
    (k+2) * 2^(k+2) < 2^(k+2) * 2^(k+2) :=
      Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.pow_pos (by decide))
    _ = 2^((k+2)+(k+2)) := (Nat.pow_add _ _ _).symm
    _ ≤ 2^twos (k+2) := Nat.pow_le_pow_right (by decide) low
    _ ≤ twos (twos (k+2)) := expBelow (by omega)
    _ ≤ iterate twos (k+2) (k+2) := by
      change _ ≤ iterate twos k (twos (twos (k+2)))
      exact Nat.le_trans (Nat.le_add_right _ k) (iterGrow twos taller k _)

theorem factor : prior * 2^prior < count + weak count := by
  have enough : 2 ≤ prior := by unfold prior; omega
  obtain ⟨_,_,a,b,c,_⟩ := gap
  exact (doubling enough).trans_le (a.trans (b.trans c.le))

#print axioms gap
#print axioms factor
end TreeThree.Spine
