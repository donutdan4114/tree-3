import TreeThree.AfterBandGrowth

/-! A variable number of occurrences at every rank followed by a
countdown of a higher band. Each setting pays for a fresh sweep. -/
namespace TreeThree.AfterBand
open GoucherRuns Band TreeResearch
open MarkerGrowth (iterate)
open FundingShapes (Bi)

variable {S : Bi} {d e r x t n m : Nat}

theorem belowRank (h : Stack Bottom d r S) (lt : d < e) : Stack Bottom e 0 S := by
  induction h with
  | base h => exact .base h
  | step a b le _ ih =>
    have ne : a ≠ e := by omega
    simpa only [if_neg ne] using Stack.step a b (le.trans lt.le) ih

def AtMost (d : Nat) (S : Bi) := ∃ r, Stack Bottom d r S

private theorem cost (lo : 9 ≤ x) (depth : d+4 ≤ x) :
    2*x + (4+(2*d+2)*(x+1)) ≤ 2*weak x := by
  have small := Nat.mul_le_mul_right (x+1) (show 2*d+2+6 ≤ 2*x by omega)
  rw [Nat.add_mul,Nat.mul_succ,Nat.mul_succ,Nat.mul_succ,Nat.mul_assoc 2 x x] at small
  rw [Nat.mul_succ]
  have big := reserve lo
  omega

/-- The x+1st copy at a rank produces the credit for a quadratic
overhead at the next rank. -/
theorem paid (lo : 9 ≤ x) (depth : d+4 ≤ x) (fit : 2*weak x ≤ t) :
    Play (Stack Bottom d (x+1)) t (2*weak (op (d+1) weak x)) := by
  have e := engine lo (show d ≤ x by omega) (start x) (x+1)
  have a := e.main x t (Nat.le_refl _) ((cost lo depth).trans fit)
  exact a.weaken includeTop (Nat.mul_le_mul_left 2 (extra d x (by omega)))

theorem sweepPlay (d x t : Nat) (lo : 9 ≤ x) (depth : d+4 ≤ x) (fit : 2*weak x ≤ t) :
    Play (AtMost d) t (2*weak (sweep d x)) := by
  induction d generalizing x t with
  | zero =>
    exact (paid lo depth fit).weaken (fun h => ⟨_,h⟩) (Nat.le_refl _)
  | succ d ih =>
    obtain ⟨xs,ok,len,form⟩ := paid lo depth fit
    have increase := diagonalGain (d+1) x (by omega)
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
    refine ⟨_,joined,by rw [List.length_append,sweep]; exact Nat.le_trans yl (Nat.le_add_left _ _),?_⟩
    intro S hs
    rcases List.mem_append.mp hs with h|h
    · exact ⟨_,form S h⟩
    · exact ⟨_,under S h⟩

private theorem underPlay (h : Play (AtMost d) t n) :
    Play (Stack Bottom (d+1) 0) t n :=
  h.weaken (fun a => belowRank a.choose_spec (Nat.lt_succ_self _)) (Nat.le_refl _)

theorem batch (d m x t : Nat) (lo : 9 ≤ x) (depth : d+4 ≤ x)
    (fit : 2*d+m+3+2*weak x ≤ t) :
    Play (Heads Bottom (d+1) 0 m) t (2*weak (iterate (sweep d) (m+1) x)) := by
  induction m generalizing x t with
  | zero =>
    exact single bottomGood
      (underPlay (sweepPlay d x _ lo depth (by omega))) (by omega)
  | succ m ih =>
    have a := underPlay (sweepPlay d x (t-(2*(d+1)+m+2)) lo depth (by omega))
    have gain := sweepGain d x (by omega)
    have b := ih (sweep d x) (t+2*weak (sweep d x)) (by omega) (by omega) (by omega)
    exact (push bottomGood (by omega) a b).weaken (fun h => h) (Nat.le_add_left _ _)

/-- One more sweep after abandoning the outer band. This step requires
only a positive occurrence count in every earlier tree. -/
theorem release (d m x t : Nat) (lo : 9 ≤ x) (depth : d+4 ≤ x)
    (h : Play (Heads Bottom (d+1) 0 m) t (2*weak x)) :
    Play Line t (2*weak x + 2*weak (sweep d x)) := by
  obtain ⟨xs,ok,len,form⟩ := h.top (Nat.le_refl _)
  obtain ⟨ys,post,yl,after⟩ := underPlay (sweepPlay d x (t+xs.length) lo depth (by omega))
  have joined := DecimalExchange.join ok post (by
    intro S hs T ht cmp
    have := order bottomGood (includeTop (form S hs)) (after T ht) cmp
    omega)
  refine ⟨_,joined,by rw [List.length_append]; omega,?_⟩
  intro S hs
  rcases List.mem_append.mp hs with h|h
  · exact Stack.line bottomGood (includeTop (form S h))
  · exact Stack.line bottomGood (after S h)

#print axioms paid
#print axioms sweepPlay
#print axioms batch
#print axioms release
end TreeThree.AfterBand
