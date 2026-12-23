import TreeThree.GuardPlay

/-! A full sweep with rank equal to the current input. The turn
invariant 2*weak x pays for both the bands and up to x guards, each
with up to x increments of size x. -/
namespace TreeThree.Guard
open GoucherRuns Band TreeResearch
open AfterBand (AtMost belowRank diagonalGain sweepGain extra)
open MarkerGrowth (iterate)

variable {x t d k : Nat}

theorem cubic (lo : 16 ≤ x) : 4*(x*(x*x)) ≤ weak x := by
  apply Nat.le_trans _ (Spine.weakExp x (by omega))
  induction x, lo using Nat.le_induction with
  | base => decide
  | succ x lo ih =>
    have sq := Nat.mul_le_mul_right x (show 16 ≤ x from lo)
    have cube := Nat.mul_le_mul_right (x*x) lo
    rw [Nat.pow_succ]
    simp only [Nat.succ_mul,Nat.mul_succ,Nat.mul_add]
    omega

theorem room (lo : 16 ≤ x) (le : k ≤ x) :
    4*(x*x) + k*(k*x+2) ≤ 2*weak x := by
  have sq := Nat.mul_le_mul_right x lo
  have cube := Nat.mul_le_mul_right (x*x) lo
  have cap := cubic lo
  have bound := Nat.mul_le_mul le (Nat.add_le_add_right (Nat.mul_le_mul_right x le) 2)
  rw [Nat.mul_add x] at bound
  omega

private theorem paid (lo : 16 ≤ x) (depth : d ≤ x) (fit : 4*(x*x) ≤ t) :
    Play (Stack Bottom d (x+1)) t (2*weak (op (d+1) weak x)) := by
  have e := engine (by omega : 9 ≤ x) depth (start x) (x+1)
  have sq := Nat.mul_le_mul_right x lo
  have small := Nat.mul_le_mul_right (x+1) (show 2*d+2 ≤ 2*x+2 by omega)
  rw [Nat.mul_succ,Nat.mul_succ,Nat.add_mul (2*x) 2 x,Nat.mul_assoc 2 x x] at small
  have a := e.main x t (Nat.le_refl _) (by rw [Nat.mul_succ]; omega)
  exact a.weaken includeTop (Nat.mul_le_mul_left 2 (extra d x (by omega)))

theorem sweepPlay (d x t : Nat) (lo : 16 ≤ x) (depth : d ≤ x) (fit : 4*(x*x) ≤ t) :
    Play (AtMost d) t (2*weak (AfterBand.sweep d x)) := by
  induction d generalizing x t with
  | zero =>
    exact (paid lo depth fit).weaken (fun h => ⟨_,h⟩) (Nat.le_refl _)
  | succ d ih =>
    obtain ⟨xs,ok,len,form⟩ := paid lo depth fit
    have increase := diagonalGain (d+1) x (by omega)
    have funds := room (lo.trans increase) (Nat.zero_le _)
    obtain ⟨ys,post,yl,after⟩ :=
      ih (op (d+1+1) weak x) (t+xs.length) (by omega) (by omega) (by omega)
    have under : ∀ T∈ys, Stack Bottom (d+1) 0 T := by
      intro T ht
      obtain ⟨_,h⟩ := after T ht
      exact belowRank h (Nat.lt_succ_self _)
    have joined := DecimalExchange.join ok post (by
      intro S hs T ht cmp
      have := order bottomGood (form S hs) (under T ht) cmp
      omega)
    refine ⟨_,joined,by rw [List.length_append,AfterBand.sweep]; exact Nat.le_trans yl (Nat.le_add_left _ _),?_⟩
    intro S hs
    rcases List.mem_append.mp hs with h|h
    · exact ⟨_,form S h⟩
    · exact ⟨_,under S h⟩

noncomputable def wave : Nat → Nat → Nat
  | 0,x => AfterBand.sweep x x
  | n+1,x => iterate (wave n) (x+1) x

theorem waveMany (n m x : Nat) (lo : 2 ≤ x) : x ≤ iterate (wave n) m x := by
  induction n generalizing m x with
  | zero =>
    induction m generalizing x with
    | zero => exact Nat.le_refl _
    | succ m ih =>
      have h : x ≤ wave 0 x := sweepGain x x lo
      exact h.trans (ih _ (lo.trans h))
  | succ n ih =>
    induction m generalizing x with
    | zero => exact Nat.le_refl _
    | succ m step =>
      have h : x ≤ wave (n+1) x := ih _ _ lo
      exact h.trans (step _ (lo.trans h))

theorem waveGain (n x : Nat) (lo : 2 ≤ x) : x ≤ wave n x := waveMany n 1 x lo

theorem plain (lo : 16 ≤ x) (fit : 4*(x*x) ≤ t) : Play Line t (2*weak (wave 0 x)) :=
  (sweepPlay x x t lo (Nat.le_refl _) fit).weaken
    (fun h => Stack.line bottomGood h.choose_spec) (Nat.le_refl _)

#print axioms cubic
#print axioms room
#print axioms plain
end TreeThree.Guard
