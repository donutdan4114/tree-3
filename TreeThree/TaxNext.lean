import TreeThree.DoubleTax
import TreeThree.HyperBound
import Mathlib.Data.Nat.Sqrt

/-! Transfer the entire previous rate to the hyper hierarchy. The open
phase supports every depth from 20 through the full seed. A one-step
shift in the input absorbs a stronger starting function, allowing the
whole operator at that same depth to be iterated floor(sqrt x) times.
A separate depth built from towers gives a purely arithmetic bound. -/
namespace TreeThree.TaxNext
open TreeResearch GlobalExchange Upper ExtraCap
open FriedmanOrderBridge (TREE)
open MarkerGrowth (iterate)
open SafeGrowth (gain iterMono last plus)
open SafeBound (base)
open DiagonalNext (Fast Chain bill diag)
open BoostNext (gainSteps forward)
open Hyper (op ladder gainFast)
open DoubleTax (rate rateMono rateMany sweep sweepMono sweepMany iterCount)
open SelfPaid (tax)
open UpperShift (count)
open UpperIter (raise cap)
open Repeated (newHigh)
open Bracket (score)
open T5Wide (Open)

theorem depthMono {n i d x : Nat} {f : Nat → Nat}
    (lo : 20 ≤ n) (s : Fast f) (h : i ≤ d) (hx : 20 ≤ x) :
    op n i f x ≤ op n d f x := by
  induction d,h using Nat.le_induction with
  | base => exact le_rfl
  | succ d _ ih =>
    exact ih.trans ((forward (Hyper.fast lo d s).1 hx (show 1 ≤ 18 by decide)).trans
      (Hyper.higher lo d s hx))

/-- The base function only needs to be compared above the smaller seed.
The level indices inside the jump may nevertheless start at zero. -/
theorem transfer {a b : Nat} (lo : 20 ≤ a) (le : a ≤ b) (d : Nat)
    {f g : Nat → Nat} (sf : Fast f) (sg : Fast g)
    (dom : ∀ {x}, a ≤ x → f x ≤ g x) (x : Nat) : op a d f x ≤ op b d g x := by
  have big := lo.trans le
  induction d generalizing f g x with
  | zero =>
    have pay (i : Nat) : bill a f i ≤ bill b g i := by
      unfold bill
      induction i with
      | zero => exact le
      | succ i ih =>
        rw [last,last g]
        have := gainSteps sg.1 big i
        exact (sf.2 ih).trans (dom (by omega))
    change iterate (bill a f) x 0 ≤ iterate (bill b g) x 0
    induction x with
    | zero => exact le_rfl
    | succ x ih =>
      rw [last,last (bill b g)]
      exact (forward sf.1 lo ih).trans (pay _)
  | succ d ih =>
    let A := ladder (op a d) f
    let B := ladder (op b d) g
    have l : Chain A := Hyper.sound lo d sf
    have r : Chain B := Hyper.sound big d sg
    have each (i z : Nat) (hz : a ≤ z) : A i z ≤ B i z := by
      induction i generalizing z with
      | zero => exact dom hz
      | succ i hi => exact ih (l.1 i) (r.1 i) (fun {x} h => hi x h) z
    change iterate (diag a A) x 0 ≤ iterate (diag b B) x 0
    induction x with
    | zero => exact le_rfl
    | succ x prev =>
      rw [last,last (diag b B)]
      exact (DiagonalNext.taller l lo prev).trans (((l.1 _).2 le).trans (each _ _ le))

theorem rateSuper {x : Nat} (h : 40 ≤ x) : rate x ≤ op base 2 gain x := by
  have c := DiagonalNext.chain SafeBound.large
  let F := DiagonalNext.family base
  have track (k : Nat) : iterate sweep k x ≤ iterate (F x) k x := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have lo : x ≤ iterate sweep k x := iterCount sweepMany (Nat.zero_le k)
      have le := DoubleTax.sweepJump (h.trans (lo.trans ih))
      rw [←DiagonalNext.old] at le
      rw [last,last (F x)]
      exact (sweepMono ih).trans (le.trans
        (DiagonalNext.taller c (by omega) (show 1 ≤ x by omega)))
  have k := DoubleTax.grow (DiagonalNext.big c SafeBound.large) (x-1)
  have e : x+1 ≤ iterate (diag base F) (x-1) 0 := by unfold F; omega
  rw [Hyper.eqSuper]
  change rate x ≤ iterate (diag base F) x 0
  conv => rhs; rw [show x = x-1+1 by omega,last]
  exact (iterCount sweepMany (Nat.div_le_self x 40)).trans
    ((track x).trans ((DiagonalNext.around SafeBound.large x).trans
      (DiagonalNext.taller c SafeBound.large e)))

def seed (x : Nat) := max (3*x+1) (rate x)
def step (d : Nat) := op 40 d seed
def run (d x : Nat) := iterate (step d) (Nat.sqrt x) x
def charge (d x : Nat) := rate (run d x)

theorem seedFast : Fast seed := by
  refine ⟨fun x _ => le_max_left _ _,?_⟩
  intro a b h
  exact max_le_max (by omega) (rateMono h)

/-- The stronger seed shifts the row index by one. A single extra
diagonal iteration pays that shift at every subsequent step. -/
theorem stepBound {d : Nat} (hd : 20 ≤ d) (x : Nat) :
    step d x + 2 ≤ op base d gain (x+1) := by
  cases d with
  | zero => omega
  | succ d =>
    have l := SafeBoost.baseSize
    have lo : 20 ≤ 40 := by decide
    have le : 40 ≤ base := by omega
    let A := ladder (op 40 d) seed
    let B := ladder (op base d) gain
    have p : Chain A := Hyper.sound lo d seedFast
    have q : Chain B := Hyper.sound SafeBound.large d gainFast
    have rows (i y : Nat) (hy : 40 ≤ y) : A i y ≤ B (i+1) y := by
      induction i generalizing y with
      | zero =>
        change seed y ≤ op base d gain y
        apply max_le
        · exact (Hyper.fast SafeBound.large d gainFast).1 y (by omega)
        exact (rateSuper hy).trans (depthMono SafeBound.large gainFast (by omega) (by omega))
      | succ i ih =>
        exact transfer lo le d (p.1 i) (q.1 (i+1)) (fun {x} h => ih x h) y
    have skip {i j : Nat} (h : i + 2 ≤ j) : diag 40 A i + 2 ≤ diag base B j := by
      have top : A i 40 ≤ B (i+1) base := ((p.1 i).2 le).trans (rows i base le)
      have bump := (gainSteps (q.1 (i+1)).1 SafeBound.large 1)
      change base + 20 ≤ B (i+1) base at bump
      have large := gainSteps (q.1 (i+1)).1
        (show 20 ≤ B (i+1) base by omega) 17
      change B (i+1) base + 20*17 ≤ iterate (B (i+1)) 18 base at large
      have up := (q.2 (i+1) base SafeBound.large).trans
        (DiagonalNext.taller q SafeBound.large h)
      unfold diag
      omega
    change iterate (diag 40 A) x 0 + 2 ≤ iterate (diag base B) (x+1) 0
    induction x with
    | zero =>
      have := DiagonalNext.big q SafeBound.large 0
      exact (show 2 ≤ 0+20 by decide).trans this
    | succ x ih =>
      rw [last,last (diag base B)]
      exact skip ih

theorem stepFast (d : Nat) : Fast (step d) :=
  Hyper.fast (by decide : 20 ≤ 40) d seedFast

theorem stepMany (d x : Nat) : x ≤ step d x := by
  have le (k : Nat) : x ≤ op 40 k seed x := by
    cases k with
    | zero =>
      exact (show x ≤ 20*x by omega).trans
        (DoubleTax.grow (DiagonalNext.high seedFast (by decide : 20 ≤ 40)) x)
    | succ k =>
      have c := Hyper.sound (by decide : 20 ≤ 40) k seedFast
      exact (show x ≤ 20*x by omega).trans
        (DoubleTax.grow (DiagonalNext.big c (by decide : 20 ≤ 40)) x)
  exact le _

theorem runMany (d x : Nat) : x ≤ run d x :=
  iterCount (stepMany d) (Nat.zero_le _)

theorem runMono (d : Nat) : Monotone (run d) := by
  intro x y h
  exact (iterMono (g:=step d) (fun e => (stepFast d).2 e) _ h).trans
    (iterCount (stepMany d) (Nat.sqrt_le_sqrt h))

theorem chargeMono (d : Nat) : Monotone (charge d) :=
  rateMono.comp (runMono d)

theorem chargeMany (d x : Nat) : x ≤ charge d x :=
  (runMany d x).trans (rateMany _)

theorem chargeZero (d : Nat) : charge d 0 = 0 := by
  rw [charge,run,show Nat.sqrt 0 = 0 by decide,iterate]
  exact (rfl : rate 0 = 0)

/-- A lower estimate using the old rate both as operation and as iteration count. -/
theorem stepStrength (d : Nat) {x : Nat} (hx : 40 ≤ x) :
    iterate rate (rate x) x ≤ step d x := by
  have lo : 20 ≤ 40 := by decide
  let g := bill 40 seed
  have start : x ≤ iterate seed x 40 := by
    have := gainSteps seedFast.1 lo x
    omega
  have mid : rate x ≤ iterate seed (x+1) 40 := by
    rw [last]
    exact (rateMono start).trans (le_max_right _ _)
  have more := gainSteps seedFast.1 (lo.trans (hx.trans (start.trans
    (forward seedFast.1 lo (show x ≤ x+1 by omega))))) x
  rw [←plus] at more
  have kick : x + rate x ≤ iterate g (x-1) 0 := by
    have y := DoubleTax.grow (DiagonalNext.high seedFast lo) (x-2)
    have e : x+1+x ≤ iterate g (x-2) 0 := by unfold g; omega
    rw [show x-1 = x-2+1 by omega,last]
    exact (show x + rate x ≤ iterate seed (x+1+x) 40 by omega).trans
      (forward seedFast.1 lo e)
  have track (j : Nat) : iterate rate j x ≤ iterate seed (x+j) 40 := by
    induction j with
    | zero => exact start
    | succ j ih =>
      rw [←Nat.add_assoc,last,last seed]
      exact (rateMono ih).trans (le_max_right _ _)
  have fit : iterate rate (rate x) x ≤ op 40 0 seed x := by
    change _ ≤ iterate g x 0
    conv => rhs; rw [show x = x-1+1 by omega,last]
    exact (track _).trans (forward seedFast.1 lo kick)
  exact fit.trans (depthMono lo seedFast (Nat.zero_le d) (by omega))

theorem strength (d : Nat) {x : Nat} (hx : 40 ≤ x) :
    iterate rate (rate x) x ≤ charge d x := by
  have top : step d x ≤ run d x :=
    iterCount (stepMany d) (show 1 ≤ Nat.sqrt x by rw [Nat.le_sqrt]; omega)
  exact (stepStrength d hx).trans (top.trans (rateMany _))

def burst (x : Nat) := iterate rate (rate x) x

theorem repeatedStrength (d : Nat) {x : Nat} (hx : 40 ≤ x) :
    iterate burst (Nat.sqrt x) x ≤ charge d x := by
  have rise (y : Nat) : y ≤ burst y := iterCount rateMany (Nat.zero_le _)
  have track (k : Nat) : iterate burst k x ≤ iterate (step d) k x := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have lo : x ≤ iterate burst k x := iterCount rise (Nat.zero_le _)
      rw [last,last (step d)]
      exact (stepStrength d (hx.trans lo)).trans ((stepFast d).2 ih)
  exact (track _).trans (rateMany _)

theorem chargeDepth {a b x : Nat} (h : a ≤ b) (hx : 40 ≤ x) : charge a x ≤ charge b x := by
  have track (k : Nat) : iterate (step a) k x ≤ iterate (step b) k x := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have big : x ≤ iterate (step b) k x := iterCount (stepMany b) (Nat.zero_le _)
      rw [last,last (step b)]
      exact ((stepFast a).2 ih).trans (depthMono (by decide : 20 ≤ 40) seedFast h (by omega))
  exact rateMono (track _)

theorem strictCharge (d : Nat) {x : Nat} (h : 40 ≤ x) : x < charge d x :=
  (runMany d x).trans_lt (DoubleTax.strictRate (h.trans (runMany d x)))

theorem available : 8 * 2^base ≤ Nat.sqrt (TREE 3) := by
  have t : base+3+(base+3) ≤ SafeBoost.count := by
    have := GoucherRuns.weakGrow (SafeBoost.early+9)
    unfold SafeBoost.count SafeBoost.credit
    unfold SafeBoost.early at *
    omega
  have hi := SafeBoost.baseSize
  have h := (Nat.pow_le_pow_right (by decide : 0 < 2) t).trans
    (Spine.weakExp SafeBoost.count (by omega))
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_comm (2^base) (2^3)] at h
  rw [Nat.le_sqrt]
  exact h.trans ((Nat.le_add_left _ _).trans SafeBoost.lower)

theorem room {d : Nat} (hd : 20 ≤ d) (le : d ≤ base) :
    8 * HyperBound.cost d ≤ Nat.sqrt (TREE 3) :=
  (Nat.mul_le_mul_left _ ((Hyper.seedCap d hd).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) le))).trans available

theorem price {d : Nat} (hd : 20 ≤ d) : HyperBound.cost d ≤ 18^(d-2) := calc
  _ ≤ 2^d := Hyper.seedCap d hd
  _ ≤ 2^(4*(d-2)) := Nat.pow_le_pow_right (by decide) (by omega)
  _ ≤ _ := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide) _

theorem reserve {x e : Nat} (pos : 1 ≤ e) (budget : 8*e ≤ Nat.sqrt x) :
    ∃ r, 8 + e*(r+(Nat.sqrt x+3)) ≤ x ∧ x ≤ 20*(e*r) := by
  let k := Nat.sqrt x
  have many : 2*(k+3) ≤ (x-8)/e := by
    rw [Nat.le_div_iff_mul_le pos]
    have weight := (Nat.mul_le_mul_right k budget).trans (Nat.sqrt_le x)
    rw [Nat.mul_assoc] at weight
    change 8*e ≤ k at budget
    have low : e*8 ≤ e*k := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_comm _ e,←Nat.mul_assoc,Nat.mul_comm e 2,Nat.mul_assoc,Nat.mul_add]
    omega
  let r := (x-8)/e - (k+3)
  have eq : (x-8)/e = r+(k+3) := by unfold r; omega
  have bound := Nat.mul_div_le (x-8) e
  have div := Nat.mod_add_div (x-8) e
  have rem := Nat.mod_lt (x-8) pos
  rw [eq] at bound div
  have t : e ≤ e*r := Nat.le_mul_of_pos_right _ (by omega)
  have u : e*(k+3) ≤ e*r := Nat.mul_le_mul_left e (by omega)
  have big := Nat.sqrt_le_self x
  refine ⟨r,?_,?_⟩
  · change 8 + e*(r+(k+3)) ≤ x
    omega
  rw [Nat.mul_add] at div
  omega

theorem reach {d r x : Nat} (hd : 20 ≤ d) (goal : x ≤ 20*(HyperBound.cost d*r)) :
    x+1 ≤ iterate (op base d gain) r base := by
  have scale := HyperCompare.promote 2 (d-2) (Nat.mul_le_mul_right r (price hd))
  rw [Nat.add_sub_of_le (by omega : 2 ≤ d)] at scale
  have paid := gainSteps (Hyper.fast SafeBound.large 2 gainFast).1 SafeBound.large
    (HyperBound.cost d*r)
  have := SafeBound.large
  exact (show x+1 ≤ base + 20*(HyperBound.cost d*r) by omega).trans (paid.trans scale)

theorem rateBound {x d : Nat} (hd : 20 ≤ d) (hx : 40 ≤ x) :
    rate x ≤ op base d gain x :=
  (rateSuper hx).trans (depthMono SafeBound.large gainFast (by omega) (by omega))

theorem tail {x d : Nat} (hd : 20 ≤ d) (hx : 40 ≤ x) :
    tax x + 11 ≤ op base d gain x := by
  have a : tax (tax x) ≤ rate x :=
    (iterCount DoubleTax.taxMany (show 2 ≤ x by omega)).trans (DoubleTax.full hx)
  have := DoubleTax.taxMany x
  have := SelfPaid.margin (tax x)
  exact (show tax x + 11 ≤ rate x by omega).trans (rateBound hd hx)

theorem capacity {d x : Nat} (hd : 20 ≤ d) (le : d ≤ base) (hx : 40 ≤ x)
    (budget : 8*HyperBound.cost d ≤ Nat.sqrt x) :
    tax (rate (charge d x)) + 11 ≤ peak x Open := by
  obtain ⟨r,paid,goal⟩ := reserve (show 1 ≤ HyperBound.cost d from Hyper.seedPos d) budget
  let F := op base d gain
  have mon : Monotone F := (Hyper.fast SafeBound.large d gainFast).2
  have track (k : Nat) : iterate (step d) k x + 1 ≤ iterate F (r+k) base := by
    induction k with
    | zero => exact reach hd goal
    | succ k ih =>
      rw [←Nat.add_assoc,last,last F]
      exact (Nat.le_succ _).trans ((stepBound hd _).trans (mon ih))
  have one : run d x ≤ iterate F (r+Nat.sqrt x) base :=
    (Nat.le_succ _).trans (track _)
  have two : charge d x ≤ iterate F (r+Nat.sqrt x+1) base := by
    rw [last]
    exact (rateBound hd (hx.trans (runMany d x))).trans (mon one)
  have three : rate (charge d x) ≤ iterate F (r+Nat.sqrt x+2) base := by
    rw [last]
    exact (rateBound hd (hx.trans (chargeMany d x))).trans (mon two)
  have four : tax (rate (charge d x)) + 11 ≤ iterate F (r+Nat.sqrt x+3) base := by
    rw [last]
    exact (tail hd ((hx.trans (chargeMany d x)).trans (rateMany _))).trans (mon three)
  rw [OpenFormula.split (by omega)]
  rw [←Nat.add_assoc] at paid
  exact four.trans (((Hyper.global SafeBound.large SafeSeed.seed le _).trans
    (FundingTail.peakMono _ paid)).trans (Nat.le_add_right _ _))

theorem funded {n : Nat} (budget : n + 11 ≤ peak (TREE 3) Open) :
    n ≤ cap count := by
  have pos : 0 < count + TREE 3 + n := by have := DoubleTax.large; omega
  obtain ⟨hi,lo⟩ := UpperIter.bound pos (by
    intro h r
    obtain ⟨a,⟨p⟩,k⟩ := r
    exact (UpperShift.realRoom p (SelfPaid.paidMore p budget)).trans k)
  have paid : iterate raise (count + TREE 3 + n) (TREE 3) ≤ FourLabels.limit :=
    (iterMono (g:=raise) (fun e => UpperIter.mono e) _ hi).trans lo
  rw [show count + TREE 3 + n = n + TREE 3 + count by omega,plus] at paid
  have recovered : iterate raise (n + TREE 3) (TREE 3) ≤ cap count :=
    (UpperIter.recoverMany count (UpperIter.start.trans (UpperIter.many _ _)) paid).1
  have := (GoucherRuns.iterGrow raise SelfPaid.rises (n+TREE 3) (TREE 3)).trans recovered
  omega

theorem recover {x : Nat} (hx : 40 ≤ x) (grid : ∃ j, x = score j)
    (budget : tax (rate x) + 11 ≤ peak (TREE 3) Open) : x ≤ DoubleTax.high := by
  have b := funded budget
  have lo : 7 ≤ cap count := by
    have := (rateMany x).trans ((DoubleTax.taxMany _).trans b)
    omega
  have ht : tax (rate x) ≤ newHigh := by
    obtain ⟨j,eq⟩ := DoubleTax.taxGrid ((show 1 ≤ x by omega).trans (rateMany _))
    rw [eq] at b ⊢
    exact Bracket.mono ((Bracket.inverse lo _).mp b)
  have hr : rate x ≤ SelfPaid.high := by
    obtain ⟨j,eq⟩ := DoubleTax.rateGrid hx
    rw [eq] at ht ⊢
    exact (SelfPaid.exactGrid _).mp ht
  obtain ⟨j,eq⟩ := grid
  rw [eq] at hr ⊢
  exact (DoubleTax.exactGrid _).mp hr

theorem constraint {d : Nat} (hd : 20 ≤ d) (le : d ≤ base) :
    charge d (TREE 3) ≤ DoubleTax.high := by
  have big : 40 ≤ TREE 3 := by have := DoubleTax.large; omega
  exact recover (big.trans (chargeMany d _)) (DoubleTax.rateGrid (big.trans (runMany d _)))
    (capacity hd le big (room hd le))

def reduce (d b : Nat) := score (Bracket.last (ClockMath.back (charge d) b))
noncomputable def high := reduce base DoubleTax.high
/-- An explicit depth below the seed, requiring no tree maxima.
Each of the 256 applications of twos takes its argument as a tower height. -/
def depth := iterate Spine.twos 256 256

theorem depthRange : 20 ≤ depth ∧ depth ≤ base := by
  have rise := GoucherRuns.iterGrow Spine.twos Spine.taller 256 256
  have mono : Monotone Spine.twos := by
    intro i j le
    induction j,le using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      change Spine.twos i ≤ 2 ^ Spine.twos j
      exact ih.trans Nat.lt_two_pow_self.le
  have big := HighFan.sizes.1.trans HighFan.sizes.2.1
  have left : depth ≤ iterate Spine.twos HighFan.prior HighFan.prior :=
    (iterMono (g:=Spine.twos) (fun e => mono e) 256 big).trans
      (SafeGrowth.iterSteps Spine.taller big)
  obtain ⟨_,a,b,c,d,e,f,_⟩ := HighFan.distance
  have bound : HighFan.result ≤ base := by
    have := GoucherRuns.weakGrow HighFan.result
    unfold base HighFan.count HighFan.length
    omega
  exact ⟨(by unfold depth; omega),left.trans (a.trans
    (b.trans (c.trans (d.trans (e.trans (f.trans bound))))))⟩

def arithmeticHigh := reduce depth DoubleTax.arithmeticHigh

theorem inverse (d b x : Nat) : charge d x ≤ b ↔ x ≤ ClockMath.back (charge d) b :=
  ClockMath.inverse (chargeMono d) (chargeZero d) (chargeMany d) b x

theorem rounded {d b : Nat} (h : charge d (TREE 3) ≤ b) :
    TREE 3 ≤ reduce d b ∧ charge d (reduce d b) ≤ b := by
  have fit := (inverse _ _ _).mp h
  have big : 7 ≤ ClockMath.back (charge d) b := by have := DoubleTax.large; omega
  refine ⟨?_,(inverse _ _ _).mpr ((Bracket.inverse big _).mpr le_rfl)⟩
  rw [Bracket.formula] at fit ⊢
  exact Bracket.mono ((Bracket.inverse big _).mp fit)

theorem sharp {d b : Nat} (h : charge d (TREE 3) ≤ b) (j : Nat) :
    charge d (score j) ≤ b ↔ score j ≤ reduce d b := by
  have fit := (inverse _ _ _).mp h
  have big : 7 ≤ ClockMath.back (charge d) b := by have := DoubleTax.large; omega
  refine ⟨fun e => Bracket.mono ((Bracket.inverse big _).mp ((inverse _ _ _).mp e)),?_⟩
  exact fun le => (chargeMono _ le).trans (rounded h).2

theorem upper : TREE 3 ≤ high :=
  (rounded (constraint SafeBound.large le_rfl)).1

theorem gap : charge base high ≤ DoubleTax.high :=
  (rounded (constraint SafeBound.large le_rfl)).2

theorem strict : high < DoubleTax.high :=
  (strictCharge base (by have := DoubleTax.large.trans upper; omega)).trans_le gap

theorem repeated : iterate rate (rate high) high ≤ DoubleTax.high :=
  (strength base (by have := DoubleTax.large.trans upper; omega)).trans gap

theorem exactGrid (j : Nat) : charge base (score j) ≤ DoubleTax.high ↔ score j ≤ high :=
  sharp (constraint SafeBound.large le_rfl) j

theorem comparison :
    TREE 3 ≤ high ∧ charge base high ≤ DoubleTax.high ∧ high < DoubleTax.high :=
  ⟨upper,gap,strict⟩

theorem arithmetic :
    TREE 3 ≤ high ∧ high ≤ arithmeticHigh ∧
    charge depth arithmeticHigh ≤ DoubleTax.arithmeticHigh ∧
    arithmeticHigh < DoubleTax.arithmeticHigh := by
  have old := DoubleTax.arithmetic.2.1
  have h := (constraint depthRange.1 depthRange.2).trans old
  have big : 40 ≤ high := by have := DoubleTax.large.trans upper; omega
  have bound : high ≤ arithmeticHigh := (sharp h _).mp
    ((chargeDepth depthRange.2 big).trans (gap.trans old))
  exact ⟨upper,bound,(rounded h).2,(strictCharge _ (big.trans bound)).trans_le (rounded h).2⟩

theorem arithmeticRepeated :
    iterate rate (rate arithmeticHigh) arithmeticHigh ≤ DoubleTax.arithmeticHigh :=
  (strength depth (by have := DoubleTax.large.trans (upper.trans arithmetic.2.1); omega)).trans
    arithmetic.2.2.1

theorem growth :
    iterate burst (Nat.sqrt high) high ≤ DoubleTax.high ∧
    iterate burst (Nat.sqrt arithmeticHigh) arithmeticHigh ≤ DoubleTax.arithmeticHigh := by
  have big : 40 ≤ high := by have := DoubleTax.large.trans upper; omega
  exact ⟨(repeatedStrength base big).trans gap,
    (repeatedStrength depth (big.trans arithmetic.2.1)).trans arithmetic.2.2.1⟩

#print axioms transfer
#print axioms stepBound
#print axioms depthRange
#print axioms growth
#print axioms strength
#print axioms capacity
#print axioms constraint
#print axioms comparison
#print axioms exactGrid
#print axioms repeated
#print axioms arithmetic
#print axioms arithmeticRepeated

end TreeThree.TaxNext
