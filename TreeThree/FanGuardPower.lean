import TreeThree.FanGuardWave

/-! Use all multiplicities from x down to two, then release the layer
and run the complete preceding width construction once more. -/
namespace TreeThree.FanGuard
open GoucherRuns Band

variable {x k t d n m : Nat}

private def Pool (d k : Nat) := Tagged d (fun u => u.k≤k)
private def Fixed (d k : Nat) := Tagged d (fun u => u.k=k)

private theorem prepend (a : Play (Fixed d (k+1)) t n) (b : Play (Pool d k) (t+n) m) :
    Play (Pool d (k+1)) t (n+m) :=
  join a b (fun h => h.le) (fun h => h.trans (Nat.le_succ _))
    (fun h g e => by have := e.1; omega)

private theorem descend (funded : Paid d) (n x t : Nat) (lo : 20 ≤ x) (le : n+2 ≤ x)
    (dep : d+1 ≤ x) (fit : budget (d+1) x ≤ t) :
    Play (Pool d (n+2)) t (2*weak (rounds (power d) (n+1) x)) := by
  induction n generalizing x t with
  | zero =>
    exact (wavePlay funded (by decide : 2≤2) lo le dep fit).weaken
      (widen (fun h => h.le)) (Nat.le_refl _)
  | succ n ih =>
    have more := waveRise (powerRise d) (n+3) x (by omega)
    have funds := room (lo.trans more) (dep.trans more)
    have a := wavePlay funded (by omega : 2≤n+3) lo le dep fit
    have b := ih (wave (power d) (n+3) x) (t+2*weak (wave (power d) (n+3) x))
      (by omega) (by omega) (by omega) (by omega)
    exact (prepend a b).weaken (fun h => h) (Nat.le_add_left _ _)

private theorem next (funded : Paid d) : Paid (d+1) := by
  intro x t lo dep fit
  have a := descend funded (x-2) x t lo (by omega) dep fit
  rw [show x-2+2=x by omega,show x-2+1=x-1 by omega] at a
  have more := roundsGain (powerRise d) (x-1) x (by omega)
  have funds := room (lo.trans more) (by omega : d ≤ rounds (power d) (x-1) x)
  have b := funded (t:=t+2*weak (rounds (power d) (x-1) x)) (lo.trans more) (by omega) (by omega)
  exact (release a b).weaken (fun h => h) (Nat.le_add_left _ _)

theorem paid (d : Nat) : Paid d := by
  induction d with
  | zero =>
    intro x t lo _ fit
    rw [budget,Nat.zero_mul,Nat.add_zero] at fit
    exact (Guard.plain (by omega : 16≤x) fit).weaken fromLine (Nat.le_refl _)
  | succ d ih => exact next ih

theorem powerPlay (lo : 20 ≤ x) (dep : d ≤ x) (fit : 2*weak x ≤ t) :
    Play (Limit d) t (2*weak (power d x)) :=
  paid d lo dep ((room lo dep).trans fit)

#print axioms paid
#print axioms powerPlay
end TreeThree.FanGuard
