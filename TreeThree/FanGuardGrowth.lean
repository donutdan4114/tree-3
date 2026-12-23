import TreeThree.FanGuardPlay

/-! One width step transforms a whole function. Use the input x as the
number of branches, run all their height differences, repeat at smaller
multiplicities down to two, then delete that width for a final run. -/
namespace TreeThree.FanGuard
open GoucherRuns Band
open MarkerGrowth (iterate)

def budget (d x : Nat) := 4*(x*x) + d*(x*(x*x+x+2))

variable {g : Nat → Nat} {x d k : Nat}

theorem quartic (lo : 20 ≤ x) : x*(x*(x*x)) ≤ weak x := by
  apply Nat.le_trans _ (Spine.weakExp x (by omega))
  induction x, lo using Nat.le_induction with
  | base => decide
  | succ x lo ih =>
    have sq := Nat.mul_le_mul_right x lo
    have cube := Nat.mul_le_mul_right (x*x) lo
    have quad := Nat.mul_le_mul_right (x*(x*x)) lo
    rw [Nat.pow_succ]
    simp only [Nat.succ_mul,Nat.mul_succ,Nat.mul_add]
    omega

theorem room (lo : 20 ≤ x) (le : d ≤ x) : budget d x ≤ 2*weak x := by
  have sq := Nat.mul_le_mul_right x lo
  have cube := Nat.mul_le_mul_right (x*x) lo
  have quad := Nat.mul_le_mul_right (x*(x*x)) lo
  have cap := quartic lo
  have bound := Nat.mul_le_mul_right (x*(x*x+x+2)) le
  unfold budget
  simp only [Nat.mul_add,Nat.mul_two,Nat.two_mul] at bound ⊢
  omega

theorem stack (dep : d ≤ x) (le : k ≤ x) :
    budget d x + k*(k*x+d+2) ≤ budget (d+1) x := by
  have a := Nat.mul_le_mul_right x le
  have b := Nat.mul_le_mul le (show k*x+d+2 ≤ x*x+x+2 by omega)
  unfold budget
  rw [Nat.succ_mul d]
  omega

def wave (g : Nat → Nat) : Nat → Nat → Nat
  | 0,x => g x
  | k+1,x => iterate (wave g k) (x+1) x

def rounds (g : Nat → Nat) : Nat → Nat → Nat
  | 0,x => x
  | m+1,x => rounds g m (wave g (m+2) x)

def boost (g : Nat → Nat) (x : Nat) := g (rounds g (x-1) x)

noncomputable def power : Nat → Nat → Nat
  | 0 => Guard.wave 0
  | d+1 => boost (power d)

def Rising (g : Nat → Nat) := ∀ x, 2≤x → x≤g x

theorem iterateGain (h : Rising g) (n x : Nat) (lo : 2≤x) : x ≤ iterate g n x := by
  induction n generalizing x with
  | zero => exact Nat.le_refl _
  | succ n ih => exact (h x lo).trans (ih _ (lo.trans (h x lo)))

theorem waveRise (h : Rising g) (k : Nat) : Rising (wave g k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact fun _ lo => iterateGain ih _ _ lo

theorem roundsGain (h : Rising g) (n x : Nat) (lo : 2 ≤ x) : x ≤ rounds g n x := by
  induction n generalizing x with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have a := waveRise h (n+2) x lo
    exact a.trans (ih _ (lo.trans a))

theorem waveFloor (h : Rising g) (k x : Nat) (lo : 2≤x) : g x ≤ wave g k x := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have a := waveRise h k x lo
    exact ih.trans (iterateGain (waveRise h k) _ _ (lo.trans a))

theorem boostFirst (h : Rising g) (x : Nat) (lo : 2≤x) : wave g x x ≤ boost g x := by
  unfold boost
  rw [show x-1=x-2+1 by omega,rounds,show x-2+2=x by omega]
  have a := waveRise h x x lo
  have b := roundsGain h (x-2) _ (lo.trans a)
  exact b.trans (h _ ((lo.trans a).trans b))

theorem powerRise (d : Nat) : Rising (power d) := by
  induction d with
  | zero => exact Guard.waveGain 0
  | succ d ih =>
    intro x lo
    exact (waveRise ih x x lo).trans (boostFirst ih x lo)

theorem powerStep (d x : Nat) (lo : 2≤x) : power d x ≤ power (d+1) x :=
  (waveFloor (powerRise d) x x lo).trans (boostFirst (powerRise d) x lo)

theorem oldWave (k : Nat) : wave (power 0) k = Guard.wave k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext x
    rw [wave,ih,Guard.wave]

#print axioms room
#print axioms boostFirst
#print axioms powerRise
end TreeThree.FanGuard
