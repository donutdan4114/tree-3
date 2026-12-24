import TreeThree.TaxLeap
import TreeThree.TaxLeapGuardPlan

/-! Isolate a full diagonal inside a single replay operator. At each
side block its current argument chooses the depth of the inner plan.
The two-green payload separates that block from its enclosing move. -/
namespace TreeThree.TaxLeap.Diagonal
open GlobalExchange (peak)
open MarkerGrowth (iterate)
open SafeGrowth (Low gain gainWeak last)
open BoostNext (Scheme gainSteps forward)
open DiagonalNext (Can Fast box fee order inside avoid contains times widen)
open Hyper (op gainFast Layer stop)
open EChain (tag)
open DGoal (Safe)
open SafeBound (base)

noncomputable def next (x : Nat) := op (x+40) (x+1) gain (x+40)
noncomputable def jump (x : Nat) := iterate next x 0
def toll (x : Nat) := start (x+40) + chargeFee (x+40) (x+1) (tag 1) 3 * 2

theorem formula (x : Nat) : toll x = 4*(x*x) + 43*x + 474 := by
  rw [toll,start,chargeFee,Hyper.tax,Hyper.gate,DiagonalNext.spikeSize,
    DiagonalNext.spikeSize,EChain.tagSize]
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one,Nat.mul_assoc]
  rw [Nat.mul_comm x 2,Nat.mul_left_comm x 2]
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

theorem starts (x : Nat) : x+40 ≤ next x := by
  have := gainSteps (Hyper.fast (by omega : 20 ≤ x+40) (x+1) gainFast).1
    (by omega : 20 ≤ x+40) 1
  exact (Nat.le_add_right _ _).trans this

theorem rises (x : Nat) : x < next x := by have := starts x; omega

theorem sidePayment (x : Nat) : toll (next x)+1 ≤ peak (toll x) Low := by
  have lo : 40 ≤ next x := by have := starts x; omega
  have hi := (funds lo).trans ((Spine.weakExp (next x) (by omega)).trans
    (gainWeak _ (by omega)))
  have f := (forward gainFast.1 (show 20 ≤ next x by omega) (by decide : 1 ≤ 18)).trans
    (Hyper.advances (by omega : 20 ≤ x+40) (x+1) gainFast (by omega))
  exact hi.trans (f.trans (Guard.global (by omega : 21 ≤ x+40) (by omega : x+1 < x+40) 2))

def marker := stop 0 (tag 2)

theorem replay : Can (Layer Safe marker) 512 jump := by
  have scheme : Scheme (Layer Safe marker) Low (box (tag 2) 1) (1*(tag 2).nodes.length+2)
      toll next := by
    refine ⟨fun x y => fee x.1 y.1,
      Hyper.store (Hyper.initial 0 (tag 2)) (DModel.limitedTag le_rfl),?_,?_⟩
    · intro X Y A B hx hy ha hb
      exact order hx.1 hy.1 ha.1 hb.1
        (inside hb.1 (avoid hb.2 (contains (by decide : 0 < 1) _)))
    intro x
    have h := sidePayment x
    rw [formula] at h
    rw [formula (next x)]
    omega
  intro m t pos has
  exact (scheme.step rises pos has).trans
    (FundingTail.peakMono _ (by rw [EChain.tagSize,formula]; omega))

theorem predecessor {x : Nat} (hx : 20 ≤ x) :
    ∃ y, x+1 ≤ y+40 ∧ x ≤ y ∧ jump x = next y := by
  let y := iterate next (x-1) 0
  have e : 40*(x-1) ≤ y := by
    suffices ∀ k, 40*k ≤ iterate next k 0 from this _
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [last,Nat.mul_succ]
      have := starts (iterate next k 0)
      omega
  refine ⟨y,by omega,by omega,?_⟩
  unfold jump
  conv => lhs; rw [show x=x-1+1 by omega,last]

theorem advances {x : Nat} (hx : 20 ≤ x) : iterate gain 18 x ≤ jump x := by
  obtain ⟨y,_,lo,eq⟩ := predecessor hx
  rw [eq]
  exact (SafeGrowth.iterMono (g:=gain) (fun h => gainFast.2 h) 18
    (show x ≤ y+40 by omega)).trans
    (Hyper.advances (by omega : 20 ≤ y+40) (y+1) gainFast (by omega))

theorem fast : Fast jump := by
  refine ⟨fun x hx => ?_,fun _ _ h => SafeGrowth.iterSteps rises h⟩
  exact (gainFast.1 _ hx).trans ((forward gainFast.1 hx (by decide : 1 ≤ 18)).trans
    (advances hx))

theorem achieve {x : Nat} (hx : base ≤ x) : TaxNext.charge x x ≤ jump x := by
  have big : 40 ≤ x := by have := SafeBoost.baseSize; omega
  obtain ⟨y,room,lo,eq⟩ := predecessor (show 20 ≤ x by omega)
  rw [eq]
  have a := (oneJump x big).trans ((Nat.le_add_right _ 2).trans
    (TaxNext.stepBound (by omega : 20 ≤ x+1) x))
  have b := TaxNext.transfer SafeBound.large (show base ≤ y+40 by omega)
    (x+1) gainFast gainFast (fun _ => le_rfl) (x+1)
  exact a.trans (b.trans (((Hyper.fast (by omega : 20 ≤ y+40) (x+1) gainFast).2 room).trans
    (TaxNext.depthMono (by omega : 20 ≤ y+40) gainFast (by omega : x+1 ≤ y+1) (by omega))))

theorem global {n d : Nat} (lo : 21 ≤ n) (cut : d < n) (r : Nat) :
    iterate (op n d jump) r n ≤ peak (start n + chargeFee n d marker 512*r) Safe := by
  have small : 512 ≤ 2^n*3 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 ≤ n)
    omega
  have seed : n ≤ peak (start n) (Layer Safe marker) :=
    widen (fun a => ⟨a.1,avoid a.2 (Hyper.toStop _ _)⟩) (supply n)
  have rich := Hyper.richUp (by omega : 20 ≤ n) (Hyper.seedRich (by omega : 20 ≤ n))
    gainFast (fun _ h => advances h) small
  have h : Plan n d Safe jump marker 512 :=
    ⟨Hyper.initial _ _,Hyper.stopLimited _ (DModel.limitedTag le_rfl),
      by rw [marker,Hyper.stop,DiagonalNext.spikeSize,DiagonalNext.spikeSize,Hyper.gate,
        EChain.tagSize]; decide,by decide,fast,rich,seed,replay⟩
  have z := promote lo cut h (realize lo cut h)
  exact widen (fun y => y.1) (times z.grows z.play (by omega) z.seed r)

#print axioms replay
#print axioms achieve
#print axioms global
end TreeThree.TaxLeap.Diagonal
