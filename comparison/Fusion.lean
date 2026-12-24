import Carrier
import Diagonal
import Sharper
import TreeThree.PhaseBudget
import TreeThree.DoubleTax

/-! Use the wider opening at no cost to either of the two final games. -/
noncomputable section
namespace TreeBounds.Fusion
open TreeThree
open PhaseBudget (width start family clock boost finish)
open MarkerGrowth (iterate)
open GoucherRuns (weak)
open GlobalExchange (peak)
open scoped Ordinal

private theorem twice (x : ℕ) (h : 3 ≤ x) : 2*x ≤ weak x := by
  apply le_trans _ (Spine.weakExp x h)
  induction x,h using Nat.le_induction with
  | base => decide
  | succ x _ ih => rw [Nat.pow_succ]; omega

theorem rows (j b : ℕ) (p : 3 ≤ b) :
    Ladder.turns j b ≤ iterate weak (2*j) b := by
  induction j generalizing b with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have h := GoucherRuns.weakGrow b
    have a := ih (weak b) (by omega)
    have c : weak b ≤ iterate weak (2*j) (weak b) :=
      SafeGrowth.iterSteps GoucherRuns.weakGrow (Nat.zero_le _)
    rw [Ladder.turns,Linked.oneColour,show 2*(j+1) = 2*j+1+1 by omega,SafeGrowth.last]
    change _ ≤ weak (iterate weak (2*j) (weak b))
    exact le_trans (by omega) (twice (iterate weak (2*j) (weak b)) (by omega))

theorem cost : Ladder.size + 12 ≤ width := by
  have count : 2 * Ladder.depth ≤ TwinRun.count := by
    rw [Linked.rowCount]
    have := TwinRun.index
    have := TwinRun.ample
    omega
  have body : Ladder.turns Ladder.depth 3 ≤ NestedRun.length :=
    (rows _ _ (by decide : 3 ≤ 3)).trans ((TwinRun.iterateMono count (by decide : 3 ≤ 4)).trans
      (NestedRun.previous.trans (NestedRun.raise (by have := NestedRun.ample; omega : 2 ≤ NestedRun.count))))
  unfold Ladder.size width
  rw [Linked.weakThree]
  have := PhaseBudget.times
  have := Trio.roundsBig.trans Trio.roundFits
  omega

def limit := Ladder.funded (9 + width)
def cap := Compare.best Diagonal.gain limit
def lower := max boost (5 + width + cap)
def previous := max Trio.lower (Compare.improved+1)

theorem paid : Ladder.limit ≤ limit := by
  have h {u w : ℕ} (a : u+12 ≤ w) : Ladder.funded u ≤ Ladder.funded (9+w) := by
    unfold Ladder.funded
    omega
  exact h cost

theorem price {x : ℕ} (h : x ≤ limit) :
    410 + 133*x + 1000*(1000 + 2*x + 10) ≤ start := by
  have a {w u : ℕ} (le : w ≤ u) (pos : 0 < Ladder.funded (9+w))
      (h : x ≤ Ladder.funded (9+w)) : 410 + 133*x + 1000*(1000 + 2*x + 10) ≤ 10+u := by
    unfold Ladder.funded at *
    omega
  exact a PhaseBudget.wideFits (Compare.oldPositive.trans (Ladder.large.trans_le paid)) h

theorem possible {x : ℕ} (hx : 0 < x) (fit : x ≤ limit) :
    Diagonal.gain x < peak start family := by
  obtain ⟨xs,ok,bad,big,enc⟩ := Diagonal.simulation hx (price fit)
  exact big.trans_le (LocalCarrier.map ok bad enc)

theorem early : lower < clock := by
  have pos : 0 < limit := Compare.oldPositive.trans (Ladder.large.trans_le paid)
  obtain ⟨x,h,fit,e⟩ := Compare.attained Diagonal.gain pos
  apply max_lt PhaseBudget.route
  have a : cap < peak start family := e.trans_lt (possible h fit)
  have := PhaseBudget.wideFits
  unfold clock
  omega

theorem gap : (F ω)^[Compare.best Compare.gain Ladder.limit]
    (Compare.best Compare.gain Ladder.limit) < cap := by
  obtain ⟨x,h,fit,e⟩ := Compare.attained Compare.gain (Compare.oldPositive.trans Ladder.large)
  rw [e]
  exact (Diagonal.gap x).trans_le (Compare.covered _ h (fit.trans paid))

theorem better : Compare.best Compare.gain Ladder.limit < cap := by
    obtain ⟨x,h,fit,e⟩ := Compare.attained Compare.gain (Compare.oldPositive.trans Ladder.large)
    rw [e]
    exact (Diagonal.strict x).trans_le (Compare.covered _ h (fit.trans paid))

private theorem add {u w k j : ℕ} (le : u+12 ≤ w) (gt : k < j) : u+k < 5+w+j := by omega

theorem improveLess : Compare.improved < 5+width+cap := add cost better
private theorem increment {u v : ℕ} (h : u < v) : u+1 ≤ v := h
theorem improveSim : Compare.improved+1 ≤ 5+width+cap := increment improveLess

theorem improves : max Trio.lower (Compare.improved+1) ≤ max boost (5+width+cap) :=
  max_le_max PhaseBudget.old improveSim

theorem lift : Repeated.climb previous < finish lower :=
  (PhaseBudget.shift (PhaseBudget.prior.trans (le_max_left _ _))).trans_le
    (PhaseBudget.rise.monotone improves)

theorem strict : previous < finish lower :=
  lt_of_le_of_lt (by have := PhaseBudget.prior; unfold Repeated.climb; omega) lift

theorem bound : finish lower < FriedmanOrderBridge.TREE 3 := by
  rw [PhaseBudget.formula]
  exact PhaseBudget.rise early

open TreeThree.Bracket (score last)
def oldHigh := min SelfPaid.high (Compare.F (Compare.F 3) - 1)
def ceiling := min DoubleTax.high
  (min (Sharper.high - 1) (Standard.F Sharper.cut Sharper.threshold - 1))
def first := last (finish lower) + 1
def finalIndex := last ceiling

private theorem room : 7 ≤ finish lower :=
  (show 7 ≤ Trio.lower from le_trans (by decide : 7 ≤ 30) PhaseBudget.prior).trans
    ((le_max_left _ _).trans strict.le)

theorem cheaper : Sharper.high - 1 < Compare.F (Compare.F 3) - 1 := by
  have calcGap {x y n : ℕ} (lo : 1000 ≤ n) (a : n < x) (b : x < y) : x-1 < y-1 := by omega
  exact calcGap DoubleTax.large Sharper.native Sharper.strict

theorem drop : ceiling < oldHigh :=
  lt_min ((min_le_left _ _).trans_lt DoubleTax.strict)
    (((min_le_right _ _).trans (min_le_left _ _)).trans_lt cheaper)

theorem upper : FriedmanOrderBridge.TREE 3 ≤ ceiling :=
  le_min DoubleTax.upper (le_min (Nat.le_sub_one_of_lt Sharper.native)
    (Nat.le_sub_one_of_lt (by rw [← Linked.colours]; exact Sharper.short)))

theorem indices : first ≤ TREEn.u 0 ∧ TREEn.u 0 ≤ finalIndex := by
  have h := bound
  have k := upper
  have big := room.trans (h.le.trans k)
  rw [TreeThree.Bracket.formula] at h k
  refine ⟨?_,(TreeThree.Bracket.inverse big _).mp k⟩
  exact Nat.lt_of_not_ge (fun bad => (not_le_of_gt h) ((TreeThree.Bracket.inverse room _).mpr bad))

theorem endpoints : finish lower < score first ∧ score finalIndex ≤ ceiling := by
  have big := room.trans (bound.le.trans upper)
  exact ⟨lt_of_not_ge (fun bad => (Nat.not_succ_le_self _) ((TreeThree.Bracket.inverse room _).mp bad)),
    (TreeThree.Bracket.inverse big _).mpr le_rfl⟩

/-- Both inequalities are strict against the stronger of the two former
estimates on the respective side. No comparison of the two methods is needed. -/
theorem comparison :
    previous < score first ∧ score first ≤ FriedmanOrderBridge.TREE 3 ∧
    FriedmanOrderBridge.TREE 3 ≤ score finalIndex ∧ score finalIndex < oldHigh :=
  ⟨strict.trans endpoints.1,(TreeThree.Bracket.mono indices.1).trans_eq TreeThree.Bracket.formula.symm,
    TreeThree.Bracket.formula.trans_le (TreeThree.Bracket.mono indices.2),endpoints.2.trans_lt drop⟩

theorem interval :
    max Trio.lower (Compare.improved+1) < score first ∧
    score first ≤ FriedmanOrderBridge.TREE 3 ∧
    FriedmanOrderBridge.TREE 3 ≤ score finalIndex ∧
    score finalIndex < min SelfPaid.high (Compare.F (Compare.F 3)-1) :=
  comparison

#check interval
#check indices
#print axioms drop
#print axioms indices
#print axioms comparison
#print axioms interval
#print axioms cost
#print axioms possible
#print axioms gap
#print axioms early
#print axioms improves
#print axioms lift
#print axioms bound
end TreeBounds.Fusion
end
