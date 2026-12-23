import TreeThree.SafeSeed

/-! A safe prefix permits an unrestricted one-colour suffix as soon as
the game allows entirely green trees. Each prefix term contains a zero. -/
namespace TreeThree.SafeCredit
open TreeResearch GlobalExchange
open GoucherRuns (weak)
open DGoal (Safe)
open SafeGrowth (Low)
open MultiOrder (Only)
open HighFan (count)

/-- Turn t+1 after n moves gives the weak game at argument n+t.
Any additional prefix moves can only increase the available budget. -/
theorem extend {t n : Nat} (h : n ≤ peak (t+1) Safe) :
    n + weak (n+t) ≤ peak (t+1) (fun T => Safe T ∨ Only 1 T) := by
  obtain ⟨xs,pre,ok,len⟩ := (peakSpec (t+1) Safe).1
  obtain ⟨ys,post,pure,size⟩ :=
    (peakSpec (n+t+1) (Inside (fun _ : Tree 2 => True) (Only 1))).1
  have tail : TreeLegal (t+1+xs.length) ys := relax post (by omega)
  have play := DecimalExchange.join pre tail (by
    intro X m Y k e
    exact (ok X m).1.1.1 (MultiOrder.ideal _ _ _ e (pure Y k).2))
  have cap := (peakSpec (t+1) (fun T => Safe T ∨ Only 1 T)).2 _ play (by
    intro T m
    rcases List.mem_append.mp m with m|m
    · exact .inl (ok T m)
    exact .inr (pure T m).2)
  rw [MultiOrder.purePeak] at size
  rw [List.length_append,len,size] at cap
  exact (Nat.add_le_add_right h _).trans cap

theorem credit :
    (count-7) + weak (count-7+9) ≤ peak 10 (fun T => Safe T ∨ Only 1 T) := by
  obtain ⟨xs,play,allowed,len⟩ := (peakSpec 8 Low).1
  have cap := (peakSpec 10 Safe).2 xs (relax play (by decide)) (fun X m => (allowed X m).1)
  rw [len] at cap
  exact extend (t:=9) (SafeSeed.seed.trans cap)

#print axioms credit
end TreeThree.SafeCredit
