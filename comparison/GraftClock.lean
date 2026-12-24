import Prefix
import TreeThree.GraftWidth

/-! A larger reserve also absorbs the earlier simulation terms. Two
candidates suffice, independently of which previous construction won. -/
noncomputable section
namespace TreeBounds.GraftClock
open Function TreeThree
open TreeThree.Bracket (score last)
open PhaseBudget (width clock start finish family)
open GraftWidth (bank)
open GlobalExchange (peak)

def limit := Ladder.funded (9+60*bank)
def cap := Compare.best Cube.gain limit
def base := max GraftWidth.extend (5+60*bank+cap)
def low := score (last (finish base)+1)

theorem funds : Prefix.limit ≤ limit := by
  have aux {b w : ℕ} (h : 64*w ≤ b) :
      Ladder.funded (9+60*w) ≤ Ladder.funded (9+60*b) := by
    unfold Ladder.funded
    omega
  exact aux GraftWidth.rich

theorem pos : 0 < Prefix.limit := Prefix.pos.trans_le Prefix.funds

theorem oldCap : Prefix.cap ≤ cap := by
  obtain ⟨x,h,fit,e⟩ := Compare.attained Cube.gain pos
  exact e.trans_le (Compare.covered Cube.gain h (fit.trans funds))

theorem possible {x : ℕ} (hx : 0 < x) (fit : x ≤ limit) :
    Cube.gain x < peak start family := by
  have a {b w : ℕ} (le : 64*b ≤ w) (p : 0 < Ladder.funded (9+60*b))
      (h : x ≤ Ladder.funded (9+60*b)) :
      410+133*x+1000*(1000+2*x+10) ≤ 10+w := by
    unfold Ladder.funded at *
    omega
  have cost : 410+133*x+1000*(1000+2*x+10) ≤ start :=
    a GraftWidth.reserve (pos.trans_le funds) fit
  obtain ⟨xs,ok,bad,big,enc⟩ := Cube.engine.simulation hx cost
  exact big.trans_le (LocalCarrier.map ok bad enc)

/-- Dropping a dominated term leaves only the local construction
and the maximum over the newly funded simulation range. -/
private theorem carry {b w c d l m e : ℕ} (r : 64*w ≤ b) (s : c ≤ d)
    (g : l+4*b ≤ m) (h : e ≤ max l (5+60*w+c)) :
    e+4*b ≤ max m (5+60*b+d) := by omega

theorem compact : Prefix.base ≤
    max PrefixWidth.extend (5+60*PrefixWidth.bank+Prefix.cap) := by
  have root : Fusion.lower+4*ExtraWidth.bank ≤
      max ExtraWidth.extend (5+60*ExtraWidth.bank+Refined.cap) := by
    have local₁ : PhaseBudget.boost + 4*ExtraWidth.bank ≤ ExtraWidth.extend :=
      PrefixWidth.raise (PhaseBudget.prior.trans PhaseBudget.old) _
    have aux {u b c d l m : ℕ} (w : u ≤ b) (s : c < d) (g : l+4*b ≤ m) :
        max l (5+u+c)+4*b ≤ max m (5+60*b+d) := by omega
    exact aux ExtraWidth.oldWidth Refined.oldCap local₁
  have drop {l m c d : ℕ} (h : m ≤ max l c) (e : d = max l (max m c)) :
      d ≤ max l c := by omega
  have r := drop root (show Refined.base = _ from rfl)
  have s := carry GuardWidth.rich Fresh.oldCap.le
    (show ExtraWidth.extend+4*GuardWidth.bank ≤ GuardWidth.extend from
      PrefixWidth.raise PrefixWidth.previous _) r
  have t := drop s (show Fresh.base = _ from rfl)
  exact drop (carry PrefixWidth.rich Prefix.oldCap PrefixWidth.localGap t) rfl

theorem improves : Prefix.base+4*bank ≤ base :=
  carry GraftWidth.rich oldCap GraftWidth.localGap compact

theorem early : base < clock := by
  obtain ⟨x,h,fit,e⟩ := Compare.attained Cube.gain (pos.trans_le funds)
  have good : cap < peak start family := e.trans_lt (possible h fit)
  have aux {b w c v : ℕ} (r : 64*b ≤ w) (h : c < v) : 5+60*b+c < 5+(w+v) := by omega
  exact max_lt GraftWidth.capacity (aux GraftWidth.reserve good)

theorem previous : 30 ≤ Prefix.base :=
  Prefix.previous.trans ((Nat.le_add_right _ _).trans Prefix.improves)

theorem lower : finish base < low ∧ low ≤ FriedmanOrderBridge.TREE 3 := by
  have h : finish base < FriedmanOrderBridge.TREE 3 := by
    rw [PhaseBudget.formula]
    exact PhaseBudget.rise early
  have lo := previous.trans ((Nat.le_add_right _ _).trans improves)
  have a : 7 ≤ finish base := by
    have m := PhaseBudget.shift lo
    unfold Repeated.climb at m
    omega
  rw [Bracket.formula] at h ⊢
  exact ⟨lt_of_not_ge (fun bad => (Nat.not_succ_le_self _)
    ((Bracket.inverse a _).mp bad)), Bracket.mono
      (Nat.lt_of_not_ge (fun bad => (not_le_of_gt h) ((Bracket.inverse a _).mpr bad)))⟩

private theorem equalIter (f : ℕ → ℕ) (i x : ℕ) :
    f^[i] x = MarkerGrowth.iterate f i x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => exact ih _

theorem lowerGap : score^[bank] Prefix.low < low := by
  have big : 3 ≤ bank := by have := GraftWidth.rich; have := GraftWidth.old; omega
  rw [equalIter]
  exact ((ScoreRun.rounded previous big).trans
    (PhaseBudget.rise.monotone improves)).trans_lt lower.1

theorem interval : Prefix.low < low ∧ low ≤ FriedmanOrderBridge.TREE 3 ∧
    FriedmanOrderBridge.TREE 3 ≤ Fresh.high :=
  ⟨Refined.inflation.trans_lt lowerGap,lower.2,Fresh.bounds.1⟩

theorem separation :
    GraftRows.jump^[GraftRows.rounds-2] PrefixWidth.bank < bank ∧
    score^[bank] Prefix.low < low ∧ low ≤ FriedmanOrderBridge.TREE 3 ∧
    FriedmanOrderBridge.TREE 3 ≤ Fresh.high :=
  ⟨by rw [equalIter]; exact GraftWidth.surplus,lowerGap,lower.2,Fresh.bounds.1⟩

#check interval
#check separation
#print axioms funds
#print axioms oldCap
#print axioms possible
#print axioms pos
#print axioms compact
#print axioms improves
#print axioms early
#print axioms lower
#print axioms lowerGap
#print axioms interval
#print axioms separation
end TreeBounds.GraftClock
end
