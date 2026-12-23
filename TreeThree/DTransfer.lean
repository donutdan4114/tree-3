import TreeThree.DPrelude
import TreeThree.DShort

/-! Turn 5 through turn 130 are occupied by trees containing L.
After that, replay each suffix move in 22 copies avoiding both F and L. -/
namespace TreeThree.DGoal
open TreeResearch GlobalExchange Small Opening
open DFour (residual)

/-- First append the best available play in the common language. -/
theorem common : 126 + peak 131 Safe ≤ residual F := by
  obtain ⟨pre,ok,n,marked⟩ := DPrelude.ready
  obtain ⟨ys,leg,all,len⟩ := (peakSpec 131 Safe).1
  have post : TreeLegal (5 + pre.length) ys := by rw [n]; exact leg
  have joined := DecimalExchange.join ok post (by
    rintro X m Y h ⟨e⟩
    obtain ⟨g⟩ := (marked X m).2
    exact (all Y h).2 ⟨e.comp g⟩)
  have h := (peakSpec 5 (Eligible F)).2 _ joined (by
    intro T m
    exact (List.mem_append.mp m).elim (fun h => (marked T h).1) (fun h => (all T h).1))
  rw [List.length_append,n,len] at h
  exact h

theorem inside {p : Bi} {f : Nat → Bi → Bi} (w : Works p f) :
    22 * residual p ≤ peak 131 Safe := by
  obtain ⟨xs,leg,all,len⟩ := (peakSpec 5 (Eligible p)).1
  obtain ⟨ys,play,size,src⟩ := ECopies.replay id f leg all
    (by decide : 22*5 + 21 ≤ 131) w.fee w.grow w.reflect
  rw [List.map_id] at play
  have h := (peakSpec 131 Safe).2 _ play (by
    intro U m
    obtain ⟨T,k,d,hd,rfl⟩ := src U m
    exact w.good T (all T k) d hd)
  rw [size,len] at h
  exact h

theorem transfer {p : Bi} {f : Nat → Bi → Bi} (w : Works p f) :
    126 + 22 * residual p ≤ residual F :=
  (Nat.add_le_add_left (inside w) 126).trans common

theorem shortBound : 126 + 22 * residual short ≤ residual F :=
  transfer DShort.works

#print axioms common
#print axioms inside
#print axioms transfer
#print axioms shortBound
end TreeThree.DGoal
