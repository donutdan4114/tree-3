import Square
import Compact
import TreeThree.TaxNext
import TreeThree.ScoreRun
import TreeThree.ExtraWidth

/-! Compare actual endpoints after rounding through the full endgame. -/
noncomputable section
namespace TreeBounds.Refined
open Function TreeThree OrdinalTrees
open TreeThree.Bracket (score last)
open PhaseBudget (width boost clock start finish family)
open ExtraWidth (bank)
open GlobalExchange (peak)
open scoped Ordinal

def limit := Ladder.funded (9+60*bank)
def cap := Compare.best Square.gain limit
def base := max ExtraWidth.extend (max (Fusion.lower + 4*bank) (5+60*bank+cap))
def first := last (finish base)+1
def low := score first

theorem funds : Fusion.limit ≤ limit := by
  have aux {b w : ℕ} (h : w ≤ b) :
      Ladder.funded (9+w) ≤ Ladder.funded (9+60*b) := by
    unfold Ladder.funded
    omega
  exact aux ExtraWidth.oldWidth

theorem pos : 0 < Fusion.limit :=
  Compare.oldPositive.trans (Ladder.large.trans_le Fusion.paid)

theorem oldCap : Fusion.cap < cap := by
  obtain ⟨x,h,fit,e⟩ := Compare.attained Diagonal.gain pos
  exact e.trans_lt ((Square.strict x).trans_le (Compare.covered Square.gain h (fit.trans funds)))

theorem possible {x : ℕ} (hx : 0 < x) (fit : x ≤ limit) :
    Square.gain x < peak start family := by
  have a {b w : ℕ} (le : 64*b ≤ w) (p : 0 < Ladder.funded (9+60*b))
      (h : x ≤ Ladder.funded (9+60*b)) :
      410+133*x+1000*(1000+2*x+10) ≤ 10+w := by
    unfold Ladder.funded at *
    omega
  have cost : 410+133*x+1000*(1000+2*x+10) ≤ start :=
    a ExtraWidth.reserve (pos.trans_le funds) fit
  obtain ⟨xs,ok,bad,big,enc⟩ := Square.engine.simulation hx cost
  exact big.trans_le (LocalCarrier.map ok bad enc)

theorem early : base < clock := by
  obtain ⟨x,h,fit,e⟩ := Compare.attained Square.gain (pos.trans_le funds)
  have good : cap < peak start family := e.trans_lt (possible h fit)
  have a {b w c d u v y : ℕ} (i : w ≤ b) (j : 64*b ≤ u) (k : c < d)
      (l : d < v) (s : y + 4*b < 5+(u+v)) :
      max (max y (5+w+c)+4*b) (5+60*b+d) < 5+(u+v) := by omega
  exact max_lt ExtraWidth.capacity
    (a ExtraWidth.oldWidth ExtraWidth.reserve oldCap good ExtraWidth.longer)

theorem improves : Fusion.lower + 4*bank ≤ base :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem previous : 30 ≤ Fusion.lower :=
  PhaseBudget.prior.trans ((le_max_left _ _).trans Fusion.improves)

theorem reach : base < finish base := by
  have le := previous.trans ((Nat.le_add_right _ _).trans improves)
  exact (Nat.le_add_right _ _).trans_lt (PhaseBudget.shift le)

theorem bound : finish base < FriedmanOrderBridge.TREE 3 := by
  rw [PhaseBudget.formula]
  exact PhaseBudget.rise early

theorem room : 7 ≤ finish base :=
  (le_trans (by decide : 7 ≤ 30) previous).trans
    ((Nat.le_add_right _ _).trans (improves.trans reach.le))

theorem lower : finish base < low ∧ low ≤ FriedmanOrderBridge.TREE 3 := by
  have h := bound
  rw [TreeThree.Bracket.formula] at h ⊢
  refine ⟨lt_of_not_ge (fun bad => (Nat.not_succ_le_self _)
    ((TreeThree.Bracket.inverse room _).mp bad)), TreeThree.Bracket.mono ?_⟩
  exact Nat.lt_of_not_ge (fun bad => (not_le_of_gt h) ((TreeThree.Bracket.inverse room _).mpr bad))

private theorem equalIter (f : ℕ → ℕ) (i x : ℕ) :
    f^[i] x = MarkerGrowth.iterate f i x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => exact ih _

theorem lowerGap : score^[bank] (score Fusion.first) < low := by
  have big : 3 ≤ bank := by
    apply le_trans _ ExtraWidth.oldWidth
    unfold width
    omega
  rw [equalIter]
  exact ((ScoreRun.rounded previous big).trans
    (PhaseBudget.rise.monotone improves)).trans_lt lower.1

theorem full :
    Square.call^[Direct.count Direct.Z] Direct.Z < low ∧
    F (Order.succ ((ω:O) ^ (2:O))) Direct.Z < low := by
  have fit : Compare.oldInput ≤ limit := Ladder.large.le.trans (Fusion.paid.trans funds)
  have six : 6 ≤ Compare.oldInput := le_trans (by decide : 6 ≤ 100000000) Larger.triple_large
  have le : cap ≤ base := (Nat.le_add_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have h : Square.gain Compare.oldInput < low :=
    ((Compare.covered Square.gain Compare.oldPositive fit).trans le).trans_lt (reach.trans lower.1)
  exact ⟨(Square.output six).trans_lt h,(Square.successor six).trans h⟩

#print axioms possible
#print axioms early
#print axioms lowerGap
#print axioms full

def ceiling := min TaxNext.high Compact.ceiling
def finalIndex := last ceiling
def high := score finalIndex
def lift (u : ℕ) := score^[u] u

theorem bounds : FriedmanOrderBridge.TREE 3 ≤ high ∧ high ≤ ceiling := by
  have k : FriedmanOrderBridge.TREE 3 ≤ ceiling := le_min TaxNext.upper Compact.tight
  have b := room.trans (bound.le.trans k)
  rw [TreeThree.Bracket.formula] at k ⊢
  exact ⟨TreeThree.Bracket.mono ((TreeThree.Bracket.inverse b _).mp k),
    (TreeThree.Bracket.inverse b _).mpr le_rfl⟩

theorem inflation {n x : ℕ} : x ≤ score^[n] x := by
  rw [equalIter]
  exact DoubleTax.iterCount TreeThree.Bracket.grows (Nat.zero_le n)

theorem monotone : Monotone lift := by
  intro i j h
  unfold lift
  rw [equalIter,equalIter]
  exact (DoubleTax.iterCount TreeThree.Bracket.grows h).trans
    (SafeGrowth.iterMono (g:=score) (fun e => TreeThree.Bracket.mono e) j h)

theorem grow {x : ℕ} (big : 6 ≤ x) : x < lift x := by
  have g := ClockMath.closeLarge x
  rw [←ExtraCap.scoreClose big] at g
  have h : x < score x := by omega
  unfold lift
  rw [equalIter]
  exact h.trans_le (DoubleTax.iterCount TreeThree.Bracket.grows (by omega : 1 ≤ x))

open DoubleTax (rate)
theorem scoreCost {x : ℕ} (big : 40 ≤ x) : score x ≤ rate x := by
  have a : score x ≤ UpperIter.raise x :=
    TreeThree.Bracket.mono ((Nat.le_add_right x 6).trans (ClockMath.binaryLarge _).1)
  have b : UpperIter.raise x ≤ SelfPaid.tax x :=
    DoubleTax.iterCount (g:=UpperIter.raise) (fun n => (Nat.le_add_right n 6).trans (UpperIter.grow n))
      (x:=x) (by omega : 1 ≤ SelfPaid.bonus x + x)
  exact (a.trans b).trans (DoubleTax.once big)

theorem iterCost {x : ℕ} (big : 40 ≤ x) (n : ℕ) :
    score^[n] x ≤ MarkerGrowth.iterate rate n x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [iterate_succ_apply',SafeGrowth.last]
    exact (TreeThree.Bracket.mono ih).trans (scoreCost (big.trans (inflation.trans ih)))

theorem paid : lift TaxNext.high ≤ DoubleTax.high :=
  ((iterCost ((by decide : 40 ≤ 1000).trans (DoubleTax.large.trans TaxNext.upper)) _).trans
    (DoubleTax.iterCount DoubleTax.rateMany (DoubleTax.rateMany _))).trans TaxNext.repeated

theorem uniform {x : ℕ} (hx : Compact.limit ≤ x) {b : O}
    (hb : Order.succ (Order.succ Compact.cut) ≤ b) (top : b ≤ StandardTransfer.index) :
    score^[high] high < Standard.F b x := by
  have h : high ≤ Compact.ceiling := bounds.2.trans (min_le_right _ _)
  exact (monotone ((h.trans (Compact.universal hx)).trans (Nat.sub_le _ _))).trans_lt
    (Compact.gap hx hb top)

theorem whole {x : ℕ} (hx : Compact.limit ≤ x) : score^[high] high < Compare.F x :=
  uniform hx (Compact.steps.trans Sharper.smaller.le) le_rfl

theorem paper :
    score^[high] high < Compare.F (Compare.F 3) ∧
    score^[high] high < Compare.F (Standard.F (S 3+2) 3) ∧
    ∀ x, (Standard.F (S 3))^[6] 3 ≤ x → score^[high] high < Compare.F x :=
  ⟨whole (Compact.edge.1.trans Sharper.enough),whole Compact.available,
   fun _ h => whole ((Compact.edge.1.trans
     (Sharper.ticksMono.monotone (by decide : 4 ≤ 6))).trans h)⟩

theorem ceilingGap : lift high ≤ Fusion.ceiling :=
  le_min ((monotone (bounds.2.trans (min_le_left _ _))).trans paid)
    (le_min (Nat.le_sub_one_of_lt (uniform (Compact.edge.1.trans Sharper.enough)
      Compact.steps Sharper.smaller.le))
      (Nat.le_sub_one_of_lt (uniform Compact.edge.1 Compact.steps Sharper.smaller.le)))

theorem upperGap : score^[high] high ≤ score Fusion.finalIndex := by
  have aux {x b : ℕ} (p : 0 < x) (a : 7 ≤ b) (h : lift x ≤ b) : lift x ≤ score (last b) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    unfold lift at *
    rw [iterate_succ_apply'] at h ⊢
    exact TreeThree.Bracket.mono ((TreeThree.Bracket.inverse a _).mp h)
  exact aux ((by decide : 0 < 1000).trans_le (DoubleTax.large.trans bounds.1))
    ((by decide : 7 ≤ 1000).trans (DoubleTax.large.trans Fusion.upper)) ceilingGap

theorem interval :
    score Fusion.first < low ∧ low ≤ FriedmanOrderBridge.TREE 3 ∧
    FriedmanOrderBridge.TREE 3 ≤ high ∧ high < score Fusion.finalIndex :=
  ⟨inflation.trans_lt lowerGap, lower.2, bounds.1,
    (grow ((by decide : 6 ≤ 1000).trans (DoubleTax.large.trans bounds.1))).trans_le upperGap⟩

theorem separation :
    score^[bank] (score Fusion.first) < low ∧
    low ≤ FriedmanOrderBridge.TREE 3 ∧ FriedmanOrderBridge.TREE 3 ≤ high ∧
    score^[high] high ≤ score Fusion.finalIndex :=
  ⟨lowerGap,lower.2,bounds.1,upperGap⟩

#check paper
#check interval
#check separation
#check full
#print axioms uniform
#print axioms paper
#print axioms paid
#print axioms bounds
#print axioms ceilingGap
#print axioms upperGap
#print axioms interval
#print axioms separation
end TreeBounds.Refined
end
