import TreeThree.ECopies
import TreeThree.CapacityPrefix

/-! Fund a linearly bounded code from a prefix in which every term
contains 101. The prefix works for any code that avoids this pattern. -/
namespace TreeThree.EFunded
open TreeResearch GlobalExchange Small Opening OpeningHC OpeningFour

def Eligible (P T : Bi) := after hit E₀ T ∧ ¬ E P T

theorem transfer {P : Bi} {c extra : Nat} (f : Nat → Bi → Bi)
    (room : 4 ≤ c*5+extra) (cap : c*5+extra ≤ 365)
    (fee : ∀ T, Eligible P T → ∀ d < c, (f d T).n ≤ c*T.n + extra)
    (grow : ∀ T, Eligible P T → ∀ d e, d < e → e < c → (f d T).n < (f e T).n)
    (reflect : ∀ S, Eligible P S → ∀ T, Eligible P T → ∀ d < c, ∀ e < c,
      E (f d S) (f e T) → E S T)
    (good : ∀ T, Eligible P T → ∀ d < c, after hit D (f d T) ∧ ¬ E (path 1 0 1) (f d T)) :
    c*5+extra-4 + c*residual P ≤ score hit D := by
  obtain ⟨xs,leg,all,len⟩ := (peakSpec 5 (Eligible P)).1
  obtain ⟨ys,play,size,src⟩ := ECopies.replay id f leg all (Nat.le_refl (c*5+extra)) fee grow reflect
  rw [List.map_id] at play
  have afterY : ∀ U ∈ ys, after hit D U ∧ ¬ E (path 1 0 1) U := by
    intro U m
    obtain ⟨T,k,d,hd,rfl⟩ := src U m
    exact good T (all T k) d hd
  obtain ⟨pre,ok,n,marked⟩ := Capacity.mixedPrefix room (cap.trans Capacity.enough)
  have post : TreeLegal (4+pre.length) ys := by rw [n]; exact play
  have joined := DecimalExchange.join ok post (by
    rintro X m Y h ⟨e⟩
    obtain ⟨g⟩ := (marked X m).2
    exact (afterY Y h).2 ⟨e.comp g⟩)
  have bound := (peakSpec 4 (after hit D)).2 _ joined (by
    intro T m
    exact (List.mem_append.mp m).elim (fun h => (marked T h).1) (fun h => (afterY T h).1))
  rw [List.length_append,size,len] at bound
  change c*5+extra-4 + c*peak 5 (Eligible P) ≤ peak 4 (after hit D)
  omega

#print axioms transfer
end TreeThree.EFunded
