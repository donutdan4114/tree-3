import CubeEngine
import TrimSeed
import TreeThree.TaxLeapFinal
import TreeThree.GuardWidth

/-! Compare both rounded endpoints with the previous interval. -/
noncomputable section
namespace TreeBounds.Fresh
open Function TreeThree OrdinalTrees
open TreeThree.Bracket (score last)
open PhaseBudget (width boost clock start finish family)
open GuardWidth (bank)
open GlobalExchange (peak)
open scoped Ordinal

def limit := Ladder.funded (9+60*bank)
def cap := Compare.best Cube.gain limit
def base := max GuardWidth.extend (max (Refined.base + 4*bank) (5+60*bank+cap))
def first := last (finish base)+1
def low := score first

theorem funds : Refined.limit ≤ limit := by
  have aux {b w : ℕ} (h : 64*w ≤ b) :
      Ladder.funded (9+60*w) ≤ Ladder.funded (9+60*b) := by
    unfold Ladder.funded
    omega
  exact aux GuardWidth.rich

theorem pos : 0 < Refined.limit := Refined.pos.trans_le Refined.funds

theorem oldCap : Refined.cap < cap := by
  obtain ⟨x,h,fit,e⟩ := Compare.attained Square.gain pos
  exact e.trans_lt ((Cube.strict x).trans_le (Compare.covered Cube.gain h (fit.trans funds)))

theorem possible {x : ℕ} (hx : 0 < x) (fit : x ≤ limit) :
    Cube.gain x < peak start family := by
  have a {b w : ℕ} (le : 64*b ≤ w) (p : 0 < Ladder.funded (9+60*b))
      (h : x ≤ Ladder.funded (9+60*b)) :
      410+133*x+1000*(1000+2*x+10) ≤ 10+w := by
    unfold Ladder.funded at *
    omega
  have cost : 410+133*x+1000*(1000+2*x+10) ≤ start :=
    a GuardWidth.reserve (pos.trans_le funds) fit
  obtain ⟨xs,ok,bad,big,enc⟩ := Cube.engine.simulation hx cost
  exact big.trans_le (LocalCarrier.map ok bad enc)

open MarkerGrowth (iterate)
open WidthBoost (jump)

private theorem raise {x : Nat} (lo : 30 ≤ x) (k : Nat) : x+k ≤ iterate jump k x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [SafeGrowth.last]
    have a := Repeated.advance (x:=iterate jump k x) (by omega) (by omega) le_rfl
    unfold Repeated.climb at a
    omega

theorem early : base < clock := by
  obtain ⟨x,h,fit,e⟩ := Compare.attained Cube.gain (pos.trans_le funds)
  have good : cap < peak start family := e.trans_lt (possible h fit)
  have a {b w c d u v y z t f : ℕ} (i : w ≤ t) (j : 64*b ≤ u) (k : c < d)
      (l : d < v) (s : z + 4*b < 5+(u+v)) (r : y+4*t ≤ z) (p : 64*t ≤ b) (q : f < c) :
      max (max z (max (max y (5+w+f) + 4*t) (5+60*t+c)) + 4*b) (5+60*b+d) <
        5+(u+v) := by omega
  exact max_lt GuardWidth.capacity
    (a ExtraWidth.oldWidth GuardWidth.reserve oldCap good GuardWidth.longerClock
      (raise (PhaseBudget.prior.trans PhaseBudget.old) _) GuardWidth.rich Refined.oldCap)

theorem improves : Refined.base + 4*bank ≤ base :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem previous : 30 ≤ Refined.base :=
  Refined.previous.trans ((Nat.le_add_right _ _).trans Refined.improves)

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

theorem lowerGap : score^[bank] Refined.low < low := by
  have big : 3 ≤ bank := by
    have := GuardWidth.rich
    have a := ExtraWidth.oldWidth
    unfold width at a
    omega
  rw [equalIter]
  exact ((ScoreRun.rounded previous big).trans
    (PhaseBudget.rise.monotone improves)).trans_lt lower.1

theorem full :
    Cube.call^[Direct.count Direct.Z] Direct.Z < low ∧
    F (Order.succ Cube.target) Direct.Z < low := by
  have fit : Compare.oldInput ≤ limit := Ladder.large.le.trans (Fusion.paid.trans (Refined.funds.trans funds))
  have six : 6 ≤ Compare.oldInput := le_trans (by decide : 6 ≤ 100000000) Larger.triple_large
  have le : cap ≤ base := (Nat.le_add_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have h : Cube.gain Compare.oldInput < low :=
    ((Compare.covered Cube.gain Compare.oldPositive fit).trans le).trans_lt (reach.trans lower.1)
  exact ⟨(Cube.output six).trans_lt h,(Cube.successor six).trans h⟩

#print axioms possible
#print axioms early
#print axioms lowerGap
#print axioms full

def ceiling := min TaxLeap.Diagonal.high TrimSeed.ceiling
def finalIndex := last ceiling
def high := score finalIndex

theorem bounds : FriedmanOrderBridge.TREE 3 ≤ high ∧ high ≤ ceiling := by
  have k : FriedmanOrderBridge.TREE 3 ≤ ceiling := le_min TaxLeap.Diagonal.upper TrimSeed.tight
  have b := room.trans (bound.le.trans k)
  rw [TreeThree.Bracket.formula] at k ⊢
  exact ⟨TreeThree.Bracket.mono ((TreeThree.Bracket.inverse b _).mp k),
    (TreeThree.Bracket.inverse b _).mpr le_rfl⟩

open Refined (lift)

theorem paid : lift TaxLeap.high ≤ TaxNext.high := by
  unfold lift
  rw [equalIter]
  exact TaxLeap.paid

theorem paidAgain : lift TaxLeap.Diagonal.high ≤ TaxLeap.high := by
  unfold lift
  rw [equalIter]
  exact TaxLeap.Diagonal.paid

theorem uniform {x : ℕ} (hx : TrimSeed.limit ≤ x) {b : O}
    (hb : Order.succ (Order.succ TrimSeed.cut) ≤ b) (top : b ≤ StandardTransfer.index) :
    score^[high] high < Standard.F b x := by
  have h : high ≤ TrimSeed.ceiling := bounds.2.trans (min_le_right _ _)
  exact (Refined.monotone ((h.trans (TrimSeed.universal hx)).trans (Nat.sub_le _ _))).trans_lt
    (TrimSeed.gap hx hb top)

theorem whole {x : ℕ} (hx : TrimSeed.limit ≤ x) : lift high < Compare.F x :=
  uniform hx (TrimSeed.steps.trans Trim.smaller.le) le_rfl

theorem paper {x : ℕ} (h : (Standard.F (S 3))^[3] 3 ≤ x) : lift high < Compare.F x :=
  whole ((TrimSeed.original TrimSeed.edge.1).trans h)

theorem ceilingGap : lift (lift high) ≤ Refined.ceiling :=
  le_min ((Refined.monotone ((Refined.monotone (bounds.2.trans
    (min_le_left _ _))).trans paidAgain)).trans paid)
    ((Refined.monotone (Refined.monotone (bounds.2.trans
      (min_le_right _ _)))).trans TrimSeed.twice)

theorem upperGap : lift (lift high) ≤ Refined.high := by
  have aux {x b : ℕ} (p : 0 < x) (a : 7 ≤ b) (h : lift x ≤ b) : lift x ≤ score (last b) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    unfold lift at *
    rw [iterate_succ_apply'] at h ⊢
    exact TreeThree.Bracket.mono ((TreeThree.Bracket.inverse a _).mp h)
  have p := (by decide : 0 < 1000).trans_le (DoubleTax.large.trans bounds.1)
  have q := (by decide : 7 ≤ 1000).trans (DoubleTax.large.trans Refined.bounds.1)
  exact aux (p.trans_le (Refined.inflation (n:=high))) (q.trans Refined.bounds.2) ceilingGap

theorem three {x : ℕ} (h : (Standard.F (S 3))^[6] 3 ≤ x) :
    lift (lift (lift high)) < Compare.F x :=
  (Refined.monotone upperGap).trans_lt (Refined.paper.2.2 _ h)

theorem interval :
    Refined.low < low ∧ low ≤ FriedmanOrderBridge.TREE 3 ∧
    FriedmanOrderBridge.TREE 3 ≤ high ∧ high < Refined.high :=
  ⟨Refined.inflation.trans_lt lowerGap, lower.2, bounds.1,
    (Refined.grow ((by decide : 6 ≤ 1000).trans (DoubleTax.large.trans bounds.1))).trans_le
      (Refined.inflation.trans upperGap)⟩

theorem separation :
    score^[bank] Refined.low < low ∧
    low ≤ FriedmanOrderBridge.TREE 3 ∧ FriedmanOrderBridge.TREE 3 ≤ high ∧
    lift (lift high) ≤ Refined.high :=
  ⟨lowerGap,lower.2,bounds.1,upperGap⟩

#check paper
#check interval
#check separation
#check full
#print axioms uniform
#print axioms paper
#print axioms paid
#print axioms paidAgain
#print axioms bounds
#print axioms ceilingGap
#print axioms upperGap
#print axioms three
#print axioms interval
#print axioms separation
end TreeBounds.Fresh
end
