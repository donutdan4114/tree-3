import TreeThree.TaxNext

/-! A whole old charge can be used both as the operator and as the
iteration count. Two additional depths suffice even with one extra call
reserved for the inverse calculation. -/
namespace TreeThree.TaxLeap
open MarkerGrowth (iterate)
open SafeGrowth (last plus iterMono)
open BoostNext (gainSteps forward)
open DiagonalNext (Fast bill more)
open TaxNext (step stepFast stepMany seedFast charge chargeMany chargeMono runMany)
open DoubleTax (iterCount rate rateMany)

variable {d x : Nat}

/-- The lower estimate for one more diagonal can start from any fast
function. The extra two calls will absorb an endgame charge. -/
theorem moreBound {f : Nat → Nat} (s : Fast f) (hx : 40 ≤ x) :
    iterate f (f x+2) x ≤ more 40 f x := by
  have lo : 20 ≤ 40 := by decide
  let g := bill 40 f
  have beginAt : x ≤ iterate f x 40 := by
    have := gainSteps s.1 lo x
    omega
  have mid : f x ≤ iterate f (x+1) 40 := by
    rw [last]
    exact s.2 beginAt
  have moreRoom := gainSteps s.1 (lo.trans (hx.trans (beginAt.trans (forward s.1 lo (show x ≤ x+1 by omega))))) (x+2)
  rw [←plus] at moreRoom
  have kick : x + (f x+2) ≤ iterate g (x-1) 0 := by
    have y := DoubleTax.grow (DiagonalNext.high s lo) (x-2)
    have e : x+1+(x+2) ≤ iterate g (x-2) 0 := by unfold g; omega
    rw [show x-1 = x-2+1 by omega,last]
    exact (show x + (f x+2) ≤ iterate f (x+1+(x+2)) 40 by omega).trans
      (forward s.1 lo e)
  have track := iterMono (g:=f) (fun e => s.2 e) (f x+2) beginAt
  rw [←plus] at track
  change _ ≤ iterate g x 0
  conv => rhs; rw [show x = x-1+1 by omega,last]
  exact track.trans (forward s.1 lo kick)

theorem stepJump (d : Nat) (hx : 40 ≤ x) :
    iterate (step d) (step d x+2) x ≤ step (d+1) x :=
  (moreBound (stepFast d) hx).trans
    (DiagonalNext.bigger (Hyper.sound (by decide : 20 ≤ 40) d seedFast) (by decide) x)

theorem oneJump (d : Nat) (hx : 40 ≤ x) :
    charge d x ≤ step (d+1) x := by
  have room : Nat.sqrt x + 1 ≤ step d x+2 := by
    have := Nat.sqrt_le_self x
    have := stepMany d x
    omega
  have a : rate (TaxNext.run d x) ≤ step d (TaxNext.run d x) :=
    (iterCount rateMany (show 1 ≤ rate (TaxNext.run d x) by
      have := (runMany d x).trans (rateMany _)
      omega)).trans (TaxNext.stepStrength d (hx.trans (runMany d x)))
  refine a.trans (Nat.le_trans ?_ (stepJump d hx))
  have le := iterCount (stepMany d) (x:=x) room
  rw [last] at le
  exact le

def burst (d x : Nat) := iterate (charge d) (charge d x) x

theorem twoJumps (d : Nat) (hx : 40 ≤ x) :
    charge d (burst d x) ≤ step (d+2) x := by
  have track (k : Nat) : iterate (charge d) k x ≤ iterate (step (d+1)) k x := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have start : x ≤ iterate (charge d) k x := iterCount (chargeMany d) (Nat.zero_le _)
      rw [last,last (step (d+1))]
      exact (oneJump d (hx.trans start)).trans ((stepFast _).2 ih)
  have level : charge d x + 1 ≤ step (d+1) x+2 := by have := oneJump d hx; omega
  have le := (track _).trans ((iterCount (stepMany (d+1)) level).trans (stepJump (d+1) hx))
  rw [last] at le
  exact le

theorem growth {k : Nat} (h : d+2 ≤ k) (hx : 40 ≤ x) :
    charge d (burst d x) ≤ charge k x := by
  have one : step k x ≤ TaxNext.run k x :=
    iterCount (stepMany k) (show 1 ≤ Nat.sqrt x by rw [Nat.le_sqrt]; omega)
  exact (twoJumps d hx).trans
    ((TaxNext.depthMono (by decide : 20 ≤ 40) seedFast h (by omega)).trans
      (one.trans (rateMany _)))

#print axioms moreBound
#print axioms oneJump
#print axioms twoJumps
#print axioms growth
end TreeThree.TaxLeap
