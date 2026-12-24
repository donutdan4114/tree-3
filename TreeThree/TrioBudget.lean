import TreeThree.TrioFunding
import TreeThree.TrioMiddle

/-! Use the two compulsory phases following the nested play to
increase the iteration count in the total lower bound. -/
namespace TreeThree.Trio
open TreeResearch GlobalExchange NativeBranches FundingShapes EJ
open T5 (frame arms high)
open EightCover (two)
open MixedOrder (Fits frameEnter frameMatch)
open Eleven (Triple)
open QuadPhase (Plain root rootSize total matchRoot upGreen highGreen highSize)
open Shift (Payload)
open Small (E)
open MarkedNext (SameTree)
open Phase (Best)

variable {w A D X Y Z : Bi} {T U V : Small.Bi} {a b : Fin 3 → Bi}
  {t k j n : Nat} {xs : List Small.Bi}

open GoucherRuns (weak)
open MarkerGrowth (iterate)
open NestedRun (gain)
open PureLevels (R)

/-- Number of decreasing paths used in the middle phase. -/
noncomputable def quota := NestedRun.length / 3
noncomputable def extra := gain quota
def rounds := R 4 NestedRun.turns

theorem reserve : 4*NestedRun.turns+2 ≤ quota := by
  let z := iterate gain (NestedRun.count-1) 12
  have a := NestedRun.ample
  have b : 12 ≤ z := NestedRun.raise (n:=0) (Nat.zero_le _)
  have first := NestedRun.previous
  have cap : NestedRun.turns ≤ z := by
    have c : NestedRun.turns ≤ iterate gain (2*NestedRun.seed) TwinRun.length :=
      NestedRun.fifth (NestedRun.seedBig.trans NestedRun.seedFits)
        NestedRun.seedFits NestedRun.seed
    have d := c.trans (NestedRun.iter _ first)
    rw [←SafeGrowth.plus] at d
    have := NestedRun.reserve
    exact d.trans (NestedRun.raise (by omega))
  have space : 16*z ≤ gain z := by
    have u := Spine.four z (by omega)
    have v := Spine.four (weak z) (by omega)
    exact Nat.le_trans (by omega : 16*z ≤ weak (weak z))
      (TwinRun.iterateMono (a:=2) (b:=z) (x:=z) (y:=z) (by omega) le_rfl)
  have eq : NestedRun.length = gain z := by
    unfold NestedRun.length z
    exact (congrArg (fun k => iterate gain k 12)
      (show NestedRun.count=NestedRun.count-1+1 by omega)).trans (SafeGrowth.last ..)
  unfold quota
  rw [eq]
  omega

theorem roundSize : 20 ≤ NestedRun.turns :=
  NestedRun.seedBig.trans (PureLevels.grows 5 _)

theorem quotaLarge : 20 ≤ quota := by
  have := roundSize
  have := reserve
  omega

theorem roundFits : rounds ≤ extra :=
  (TwinRun.fourthFits roundSize).trans (TwinRun.iterateMono reserve (by have := reserve; omega))

theorem roundsBig : 20 ≤ rounds := roundSize.trans (PureLevels.grows 4 _)

theorem pairLower : extra ≤ middle (initial+thick initial) := by
  have := thickLower
  exact middleLower (n:=quota) (x:=quota) (by have := quotaLarge; omega)
    (by have : 3 ≤ initial := (by decide); unfold quota; omega)

theorem singleLower : weak extra ≤ weak (next initial-3) := by
  apply FundingTail.peakMono
  have := pairLower
  unfold next
  have : 3 ≤ initial := by decide
  omega

#print axioms reserve
#print axioms roundFits
#print axioms pairLower
#print axioms singleLower

end TreeThree.Trio
