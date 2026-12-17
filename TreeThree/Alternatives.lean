import TreeThree.Funding
import TreeThree.Tuples

/-!
Competing plays for the layer exchange. Both lower comparisons use the
explicit lists in Layers and do not need the upper estimate on vectors.
-/
namespace TreeThree.Alternatives
open TreeResearch CombLevels GlobalExchange

/-- Play the two adjacent layers in descending order. -/
theorem doubleLayer (u m : Nat) :
    Layers.step m (Layers.step (m+1) u) ≤ u + peak u (Fixed.atLeast m) := by
  obtain ⟨xs,ok,above,len⟩ := Layers.blocks m 2 u
  have cap := (peakSpec u (Fixed.atLeast m)).2 _ ok (by
    intro X hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    exact ⟨w,canonical _,above w hw⟩)
  rw [List.length_map] at cap
  change Layers.run m 2 u ≤ _
  rw [←len]
  exact Nat.add_le_add_left cap u

/-- A prefix using only higher fork counts leaves the entire m-fork
layer available at the next turn. -/
theorem finish {u m : Nat} {pre : List (Tree 1)} (ok : TreeLegal u pre)
    (above : ∀ X ∈ pre, Fixed.atLeast (m+1) X) :
    Layers.step m (u+pre.length) ≤ u + peak u (Fixed.atLeast m) := by
  obtain ⟨ys,legal,level,len⟩ := Layers.layer m (u+pre.length)
  have combined := DecimalExchange.join ok legal (by
    intro X hx Y hy e
    obtain ⟨v,rep,hv⟩ := above X hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hy
    have := forkMono (FinalLines.comp rep.2.2 e)
    have := level w hw
    omega)
  have cap := (peakSpec u (Fixed.atLeast m)).2 _ combined (by
    intro X hx
    rcases List.mem_append.mp hx with left|right
    · obtain ⟨v,rep,hv⟩ := above X left
      exact ⟨v,rep,by omega⟩
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp right
      exact ⟨w,canonical _,(level w hw).ge⟩)
  rw [List.length_append,List.length_map] at cap
  omega

/-- Between the fixed prefix and the m-fork layer we may insert a full
maximizing play of surviving higher-fork combs. -/
theorem continueAt {u m : Nat} {pre : List (Tree 1)} (ok : TreeLegal u pre)
    (above : ∀ X ∈ pre, Fixed.atLeast (m+1) X) :
    let j := u+pre.length
    Layers.step m (j + peak j (Funding.Pool m pre)) ≤ u + peak u (Fixed.atLeast m) := by
  obtain ⟨xs,legal,allow,len⟩ := (peakSpec (u+pre.length) (Funding.Pool m pre)).1
  have extended := DecimalExchange.join ok legal (by
    intro X hx Y hy
    exact (allow Y hy).2 X hx)
  have cap := finish (m:=m) extended (by
    intro X hx
    rcases List.mem_append.mp hx with left|right
    · exact above X left
    · exact (allow X right).1)
  rw [List.length_append,←Nat.add_assoc,len] at cap
  exact cap

#print axioms doubleLayer
#print axioms continueAt
end TreeThree.Alternatives
