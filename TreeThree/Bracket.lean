import TreeThree.JointHorizon
import TreeThree.BandTail
import TreeThree.Agreement
import TreeThree.Strict
import TreeThree.MarkerBound

/-!
Translate the bounds into an interval for the unknown starting turn of
the comb game. Conversely, using only the interval and the known exact
endgame gives bounds of the required form on both sides. No tree histories
are searched when inverting the endgame function.
-/
namespace TreeThree.Bracket
open CombReplay (tower)
open FriedmanOrderBridge (TREE)
open GoucherRuns (weak)

def score (t : Nat) := 4*tower (Layers.endpoint t - 3) - 1

theorem formula : TREE 3 = score (TREEn.u 0) := Optimum.tree 0

theorem grows (t : Nat) : t ≤ score t := by
  have := Layers.endpoint_ge t
  have := TowerResidues.grow (Layers.endpoint t - 3)
  unfold score
  omega

theorem mono {a b : Nat} (h : a ≤ b) : score a ≤ score b := by
  have base := Layers.endpoint_mono h
  by_cases eq : Layers.endpoint a - 3 = Layers.endpoint b - 3
  · simp only [score,eq]; exact Nat.le_refl _
  have := TREEnDigits.towerStrict (by omega : Layers.endpoint a - 3 < Layers.endpoint b - 3)
  unfold score
  omega

theorem strict {a b : Nat} (lo : 3 ≤ a) (h : a < b) : score a < score b := by
  have start := Layers.endpoint_ge a
  have lt := Layers.endpoint_strict h
  have := TREEnDigits.towerStrict (by omega : Layers.endpoint a - 3 < Layers.endpoint b - 3)
  have := TowerResidues.grow (Layers.endpoint a - 3)
  unfold score
  omega

/-- Lower endpoint of the adjacent pair straddling b. The right endpoint
is excluded. Both subintervals have at most half the length rounded up. -/
def bisect (b l r : Nat) : Nat :=
  if l+1 < r then
    let m := (l+r)/2
    if score m ≤ b then bisect b m r else bisect b l m
  else l
termination_by r-l
decreasing_by all_goals omega

theorem adjacent {b l r : Nat} (left : score l ≤ b) (right : b < score r) :
    score (bisect b l r) ≤ b ∧ b < score (bisect b l r + 1) := by
  have lt : l < r := by
    by_contra h
    have := mono (show r ≤ l by omega)
    omega
  rw [bisect]
  split
  · dsimp only
    split
    · exact adjacent (by assumption) right
    · exact adjacent left (by omega)
  · rw [show l+1=r by omega]
    exact ⟨left,right⟩
termination_by r-l
decreasing_by all_goals omega

def last (b : Nat) := bisect b 0 (b+1)

theorem inverse {b : Nat} (large : 7 ≤ b) (x : Nat) : score x ≤ b ↔ x ≤ last b := by
  have left : score 0 ≤ b := large
  have right : b < score (b+1) := grows _
  have span : score (last b) ≤ b ∧ b < score (last b+1) := adjacent left right
  constructor
  · intro h
    by_contra bad
    have := mono (by omega : last b + 1 ≤ x)
    omega
  · exact fun h => (mono h).trans span.1

noncomputable def target := BandTail.count + weak BandTail.count

/-- Also use what the coloured stage guarantees before any green-only
moves. The arithmetic marker construction is retained as a separate floor. -/
noncomputable def early :=
  max MarkerBound.floor (Bootstrap.noncomb (BandTail.count-2) (BandTail.count+1))

noncomputable def low := max early (last (target-1)+1)
def high := last Joint.limit

theorem enough : 8 ≤ target := by
  have a := BandTail.extra
  have b := GoucherRuns.weakGrow Band.count
  have c : 7 ≤ Band.count := by unfold Band.count; omega
  unfold target
  omega

theorem early_le : early ≤ TREEn.u 0 := by
  have funds := BandTail.colour.trans (MultiOrder.funded 0)
  have a := BandTail.extra
  have c : 7 ≤ Band.count := by unfold Band.count; omega
  exact Nat.max_le.mpr ⟨MarkerBound.noncombFloor 0,Bootstrap.floor_at funds (by omega) (by omega)⟩

/-- This equivalence is exact for the known constraints. It says nothing
about the attainability of a proposed input lying inside the interval. -/
theorem admissible (x : Nat) :
    low ≤ x ∧ x ≤ high ↔ early ≤ x ∧ target ≤ score x ∧ score x ≤ Joint.limit := by
  have start := enough
  have ok : target ≤ Joint.limit := BandTail.lower.trans Joint.upper
  have a := inverse (by omega : 7 ≤ target-1) x
  have b := inverse (by omega : 7 ≤ Joint.limit) x
  unfold low high
  omega

theorem interval : low ≤ TREEn.u 0 ∧ TREEn.u 0 ≤ high := by
  rw [admissible,←formula]
  exact ⟨early_le,BandTail.lower,Joint.upper⟩

theorem bounds :
    target ≤ score low ∧ score low ≤ TREE 3 ∧ TREE 3 ≤ score high ∧
    score high ≤ Joint.limit ∧ Joint.limit ≤ Horizon.limit := by
  obtain ⟨a,b⟩ := interval
  have lo := (admissible low).mp ⟨Nat.le_refl _,a.trans b⟩
  have hi := (admissible high).mp ⟨a.trans b,Nat.le_refl _⟩
  rw [formula]
  exact ⟨lo.2.1,mono a,mono b,hi.2.2,Joint.comparison.2⟩

theorem packed : TREE 3 = Packed.value (score high) := by
  apply Packed.formula
  rw [←FriedmanOrderBridge.TREE_eq_native]
  exact bounds.2.2.1

#print axioms inverse
#print axioms admissible
#print axioms interval
#print axioms bounds
#print axioms packed
end TreeThree.Bracket
