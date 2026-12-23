import TreeThree.HighFanGrowth

/-! The full diagonal recursion is funded by one quartic initial
allowance. Every completed run pays for the next refreshed allowance. -/
namespace TreeThree.HighFan
open GoucherRuns
open Band (Play)
open MarkerGrowth (iterate)

def Paid (h k : Nat) := ∀ {x t}, 20 ≤ x → h ≤ x → k ≤ x → budget h k x ≤ t →
  Play (Below h k) t (2*weak (wave (power h) k x))

variable {h k b x t : Nat}

private theorem block (p : Paid h k) (lo : 20≤x) (a : h≤x) (c : k+1≤x)
    (e : b≤x) (fit : budget h (k+1) x ≤ t) :
    Play (Front h k b) t (2*weak (wave (power h) k x)) := by
  have cap := (stack a c e).trans fit
  exact wrap (by omega) (p lo a (by omega) (by omega))

private theorem countdown (p : Paid h k) (lo : 20≤x) (a : h≤x) (c : k+1≤x)
    (e : b≤x) (fit : budget h (k+1) x ≤ t) :
    Play (Heads h k b) t (2*weak (iterate (wave (power h) k) (b+1) x)) := by
  induction b generalizing x t with
  | zero =>
    exact (block p lo a c e fit).weaken
      (fun s => ⟨_,Nat.le_refl _,s⟩) (Nat.le_refl _)
  | succ b ih =>
    have up := waveRise (powerRise h) k x (by omega)
    have funds := room (lo.trans up) (a.trans up) (c.trans up)
    have rest := ih (x:=wave (power h) k x) (t:=t+2*weak (wave (power h) k x))
      (by omega) (by omega) (by omega) (by omega) (by omega)
    exact (prepend (block p lo a c e fit) rest).weaken (fun s => s) (Nat.le_add_left _ _)

private theorem endIter (g : Nat → Nat) (n x : Nat) :
    iterate g (n+1) x = g (iterate g n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih _

private theorem extra (p : Paid h k) : Paid h (k+1) := by
  intro x t lo a c fit
  let y := iterate (wave (power h) k) (x+1) x
  have more : x ≤ y := FanGuard.iterateGain (waveRise (powerRise h) k) _ _ (by omega)
  have funds := room (lo.trans more) (a.trans more) (by omega : k≤y)
  have tail := p (x:=y) (t:=t+2*weak y) (by omega) (by omega) (by omega) (by omega)
  have both := release (countdown p lo a c (Nat.le_refl _) fit) tail
  rw [wave,endIter _ (x+1)]
  exact both.weaken (fun s => s) (Nat.le_add_left _ _)

theorem paid (h k : Nat) : Paid h k := by
  induction h generalizing k with
  | zero =>
    induction k with
    | zero =>
      intro x t lo _ _ fit
      simp only [budget,Nat.zero_mul,Nat.add_zero] at fit
      exact (FanGuard.paid x lo (Nat.le_refl _) fit).weaken Below.base (Nat.le_refl _)
    | succ _ ih => exact extra ih
  | succ h ih =>
    induction k with
    | zero =>
      intro x t lo a _ fit
      rw [← reset] at fit
      have s := ih x lo (by omega) (Nat.le_refl _) fit
      exact s.weaken (fun g => g.raise (by omega)) (Nat.le_refl _)
    | succ _ step => exact extra step

theorem powerPlay (lo : 20 ≤ x) (a : h ≤ x) (fit : 2*weak x ≤ t) :
    Play (Below h 0) t (2*weak (power h x)) :=
  paid h 0 lo a (Nat.zero_le _) ((room lo a (Nat.zero_le _)).trans fit)

#print axioms paid
#print axioms powerPlay
end TreeThree.HighFan
