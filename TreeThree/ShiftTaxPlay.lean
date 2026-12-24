import TreeThree.ShiftTaxPair

/-! Run the same arithmetic diagonal as TaxLeap.Diagonal under the
stronger postcondition that every move avoids the two-green tag. -/
namespace TreeThree.ShiftTax
open TaxLeap (start chargeFee)
open TaxLeap.Diagonal (next jump starts rises fast advances)
open GlobalExchange (peak)
open MarkerGrowth (iterate)
open SafeGrowth (Low gain gainWeak last)
open BoostNext (Scheme gainSteps forward)
open DiagonalNext (Can Fast box fee order inside avoid contains times widen)
open Hyper (op gainFast Layer stop)
open EChain (tag)
open DGoal (Safe)
open SafeBound (base)

def toll (x : Nat) := start (x+40) + chargeFee (x+40) (x+1) pairMark 3 * 2

theorem formula (x : Nat) : toll x = 6*(x*x) + 59*x + 506 := by
  rw [toll,start,chargeFee,Hyper.tax,Hyper.gate,DiagonalNext.spikeSize,
    DiagonalNext.spikeSize,markerSize]
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one,Nat.mul_assoc]
  rw [Nat.mul_comm x (3*2),Nat.mul_left_comm x (3*2)]
  omega

theorem funds {y : Nat} (h : 40 ≤ y) : toll y + 1 ≤ 2^y := by
  rw [formula]
  induction y,h using Nat.le_induction with
  | base => decide
  | succ y hy ih =>
    rw [Nat.pow_succ,Nat.mul_succ,Nat.succ_mul,Nat.succ_mul]
    have eq : (y+1)*y = y*y+y := Nat.succ_mul y y
    have := Nat.mul_le_mul_right y hy
    omega

theorem sidePayment (x : Nat) : toll (next x)+1 ≤ peak (toll x) Plain := by
  have lo : 40 ≤ next x := by have := starts x; omega
  have hi := (funds lo).trans ((Spine.weakExp (next x) (by omega)).trans
    (gainWeak _ (by omega)))
  have f := (forward gainFast.1 (show 20 ≤ next x by omega) (by decide : 1 ≤ 18)).trans
    (Hyper.advances (by omega : 20 ≤ x+40) (x+1) gainFast (by omega))
  exact hi.trans (f.trans (inner (by omega : 21 ≤ x+40) (by omega : x+1 < x+40) 2))

def marker := stop 0 (tag 1)

theorem replay : Can (Layer Low marker) 512 jump := by
  have scheme : Scheme (Layer Low marker) Plain (box (tag 1) 1) (1*(tag 1).nodes.length+2)
      toll next := by
    refine ⟨fun x y => fee x.1.1 y.1,
      fun x a => TaxLeap.Guard.store (TaxLeap.Guard.guarded 0) (DModel.limitedTag (by decide)) x
        ⟨plainLow a,a.2⟩,?_,?_⟩
    · intro X Y A B hx hy ha hb
      exact order hx.1.1 hy.1.1 ha.1 hb.1
        (inside hb.1 (avoid hb.2 (contains (by decide : 0 < 1) _)))
    intro x
    have h := sidePayment x
    rw [formula] at h
    rw [formula (next x)]
    omega
  intro m t pos has
  exact (scheme.step rises pos has).trans
    (FundingTail.peakMono _ (by rw [EChain.tagSize,formula]; omega))

theorem outerValid (d : Nat) : TaxLeap.Guard.Valid d marker Low := by
  refine ⟨fun x => x.1,?_⟩
  intro a X A m ok f x y
  apply (TaxLeap.Guard.guarded d).keep _ _ x y
  · exact ⟨ok.1,fun k big u no => ok.2 k big u
      (Hyper.stopAvoid (by omega : 0+3 < k) no)⟩
  · exact fun p => f (TaxLeap.Guard.stopFree 0 p)

theorem global {n d : Nat} (lo : 21 ≤ n) (cut : d < n) (r : Nat) :
    iterate (op n d jump) r n ≤ peak (start n + chargeFee n d marker 512*r) Low := by
  have small : 512 ≤ 2^n*3 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 ≤ n)
    omega
  have seed : n ≤ peak (start n) (Layer Low marker) :=
    widen (fun a => ⟨a.1,avoid a.2 (Hyper.toStop _ _)⟩) (TaxLeap.Guard.supply n)
  have rich := Hyper.richUp (by omega : 20 ≤ n) (Hyper.seedRich (by omega : 20 ≤ n))
    gainFast (fun _ h => advances h) small
  have h : TaxLeap.Guard.Plan n d Low jump marker 512 :=
    ⟨outerValid _,Hyper.stopLimited _ (DModel.limitedTag (by decide)),
      by rw [marker,Hyper.stop,DiagonalNext.spikeSize,DiagonalNext.spikeSize,Hyper.gate,
        EChain.tagSize]; decide,by decide,fast,rich,seed,replay⟩
  have z := TaxLeap.Guard.promote lo cut h (TaxLeap.Guard.realize lo cut h)
  exact widen (fun y => y.1) (times z.grows z.play (by omega) z.seed r)

#print axioms replay
#print axioms global
end TreeThree.ShiftTax
