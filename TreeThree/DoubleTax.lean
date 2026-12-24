import TreeThree.SelfPaidBound

/-! The open game supports a diagonal hierarchy of arithmetic comparisons.
At level zero take the entire previous tax. At each successor apply
the half-length iteration operator twice. For x ≥ 40 the new rate
dominates x iterations of level x−1 on x. Funding this rate, then
inverting on the score grid, strictly tightens both upper bounds. -/
namespace TreeThree.DoubleTax
open TreeResearch GlobalExchange Upper ExtraCap
open FriedmanOrderBridge (TREE)
open UpperShift (count)
open MarkerGrowth (iterate)
open UpperIter (raise cap)
open Bracket (score)
open Repeated (newHigh)
open SafeGrowth (iterSteps iterMono last plus gain pay rise)
open SafeBound (base)
open SelfPaid (tax taxMono diagonal bonus diagonalMono diagonalGain)
open T5Wide (Open)

/-- A half-length diagonal, always charging for at least one iteration. -/
def lift (g : Nat → Nat) (x : Nat) := iterate g (x/2+1) x

/-- The initial level is the whole previous tax. Each successor takes two diagonals. -/
def level : Nat → Nat → Nat
  | 0 => tax
  | h+1 => lift (lift (level h))

def sweep (x : Nat) := iterate (level (x-1)) x x
def rate (x : Nat) := iterate sweep (x/40) x

theorem iterCount {g : Nat → Nat} (ex : ∀ x, x ≤ g x) {i j x : Nat} (h : i ≤ j) :
    iterate g i x ≤ iterate g j x := by
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [last]; exact ih.trans (ex _)

theorem taxMany (x : Nat) : x ≤ tax x := UpperIter.many _ _

theorem liftMany {g : Nat → Nat} (ex : ∀ x, x ≤ g x) (x : Nat) : g x ≤ lift g x :=
  iterCount ex (show 1 ≤ x/2 + 1 by omega)

theorem liftEx {g : Nat → Nat} (ex : ∀ x, x ≤ g x) (x : Nat) : x ≤ lift g x :=
  (ex x).trans (liftMany ex x)

theorem liftMono {g : Nat → Nat} (ex : ∀ x, x ≤ g x) (m : Monotone g) :
    Monotone (lift g) := by
  intro x y h
  exact (iterMono (g:=g) (fun e => m e) _ h).trans
    (iterCount ex (Nat.add_le_add_right (Nat.div_le_div_right h) _))

theorem levelMany (h x : Nat) : x ≤ level h x := by
  induction h generalizing x with
  | zero => exact taxMany _
  | succ h ih => exact liftEx (liftEx ih) x

theorem levelMono (h : Nat) : Monotone (level h) := by
  induction h with
  | zero => exact taxMono
  | succ h ih => exact liftMono (liftEx (levelMany h)) (liftMono (levelMany h) ih)

theorem taller {h k : Nat} (hk : h ≤ k) (x : Nat) : level h x ≤ level k x := by
  induction k,hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    exact ih.trans ((liftMany (levelMany k) x).trans (liftMany (liftEx (levelMany k)) x))

theorem repeatLevel {h k : Nat} (hk : h ≤ k) (d x : Nat) :
    iterate (level h) d x ≤ iterate (level k) d x := by
  induction d with
  | zero => exact le_rfl
  | succ d ih => rw [last,last (level k)]; exact (levelMono h ih).trans (taller hk _)

theorem sweepMany (x : Nat) : x ≤ sweep x :=
  iterCount (levelMany _) (Nat.zero_le _)

theorem sweepTax (x : Nat) : iterate tax x x ≤ sweep x :=
  repeatLevel (Nat.zero_le _) x x

theorem rateMany (x : Nat) : x ≤ rate x :=
  iterCount sweepMany (Nat.zero_le _)

theorem sweepMono : Monotone sweep := by
  intro x y h
  exact (repeatLevel (Nat.sub_le_sub_right h 1) x x).trans
    ((iterMono (g:=level (y-1)) (fun e => levelMono _ e) _ h).trans (iterCount (levelMany _) h))

theorem rateMono : Monotone rate := by
  intro x y h
  exact (iterMono (g:=sweep) (fun e => sweepMono e) _ h).trans
    (iterCount sweepMany (Nat.div_le_div_right h))

theorem taxPay {x : Nat} (h : 40 ≤ x) : tax x ≤ pay base x := by
  let i := x/2
  have start : x ≤ iterate gain i base := by
    have q := BoostNext.gainSteps Hyper.gainFast.1 SafeBound.large i
    unfold i at *
    omega
  have track (k : Nat) : iterate diagonal k x ≤ iterate gain (i+k) base := by
    induction k with
    | zero => exact start
    | succ k ih =>
      rw [←Nat.add_assoc,last,last gain]
      exact (diagonalMono ih).trans (diagonalGain (h.trans
        (start.trans (iterSteps rise (Nat.le_add_right i k)))))
  have a : x ≤ bonus x :=
    (UpperIter.many _ _).trans (SelfPaid.bonusLong (by omega))
  have b : x ≤ diagonal (bonus x) := a.trans (UpperIter.many _ _)
  have bound : tax x ≤ diagonal (diagonal (bonus x)) := by
    rw [tax,plus]
    exact (iterMono (g:=raise) (fun r => UpperIter.mono r) x
      (iterMono (g:=raise) (fun r => UpperIter.mono r) (bonus x) a)).trans
      (iterSteps SelfPaid.rises b)
  have t := track (x/4+1+1)
  rw [last,last diagonal] at t
  exact bound.trans (t.trans (iterSteps rise (show i+(x/4+1+1) ≤ x by unfold i; omega)))

open BoostNext (power sound gainSteps)

theorem grow {f : Nat → Nat} (h : ∀ x, x + 20 ≤ f x) (d : Nat) :
    20*d ≤ iterate f d 0 := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [last,Nat.mul_succ]
    have := h (iterate f d 0)
    omega

theorem liftBound {g f : Nat → Nat} {b : Nat} (ex : ∀ x, x ≤ g x) (m : Monotone g)
    (bound : ∀ {x}, 40 ≤ x → g x ≤ f x) (grow : ∀ d, 20*d ≤ iterate f d b)
    {x : Nat} (hx : 40 ≤ x) : lift g x ≤ iterate f x b := by
  let i := x - (x/2+1)
  have track (k : Nat) : iterate g k x ≤ iterate f (i+k) b := by
    induction k with
    | zero =>
      have q := grow i
      change x ≤ iterate f i b
      exact (show x ≤ 20*i by unfold i; omega).trans q
    | succ k ih =>
      rw [←Nat.add_assoc,last,last f]
      have start : x ≤ iterate g k x := iterCount ex (Nat.zero_le k)
      exact (m ih).trans (bound (hx.trans (start.trans ih)))
  have t := track (x/2+1)
  rw [show i+(x/2+1) = x by unfold i; omega] at t
  exact t

theorem levelBound (h : Nat) {x : Nat} (hx : 40 ≤ x) :
    level h x ≤ power base (h+1) x := by
  induction h generalizing x with
  | zero =>
    rw [level,BoostNext.one]
    have gr := grow (SafeGrowth.pays SafeBound.large)
    have le : x ≤ iterate (pay base) (x-1) 0 := (show x ≤ 20*(x-1) by omega).trans (gr _)
    unfold SafeGrowth.jump
    conv => rhs; rw [show x = x-1+1 by omega,last]
    exact (taxPay hx).trans (iterSteps rise le)
  | succ h ih =>
    have q := (sound SafeBound.large (h+1)).1
    have gr (d : Nat) : 20*d ≤ iterate (power base (h+1)) d base :=
      (Nat.le_add_left _ _).trans (gainSteps q SafeBound.large _)
    have step {y : Nat} (hy : 40 ≤ y) :
        lift (level h) y ≤ BoostNext.pay base (h+1) y :=
      liftBound (levelMany h) (levelMono h) ih gr hy
    have more := grow (BoostNext.high q SafeBound.large)
    rw [level,BoostNext.step]
    exact liftBound (liftEx (levelMany h)) (liftMono (levelMany h) (levelMono h)) step more hx

theorem sweepJump {x : Nat} (h : 40 ≤ x) :
    sweep x ≤ BoostNext.jump base x := by
  have track (k : Nat) : iterate (level (x-1)) k x ≤ iterate (power base x) k x := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have start : x ≤ iterate (level (x-1)) k x := iterCount (levelMany _) (Nat.zero_le k)
      have t := levelBound (x-1) (h.trans (start.trans ih))
      rw [show x-1+1=x by omega] at t
      rw [last,last (power base x)]
      exact (levelMono _ ih).trans t
  have lo := grow (BoostNext.diagBig SafeBound.large) (x-1)
  have e : x+1 ≤ iterate (BoostNext.diag base) (x-1) 0 := by omega
  unfold BoostNext.jump
  conv => rhs; rw [show x = x-1+1 by omega,last]
  exact (track x).trans ((BoostNext.around SafeBound.large x).trans
    (BoostNext.taller SafeBound.large SafeBound.large e))

theorem capacity {x : Nat} (h : 1000 ≤ x) : tax (rate x) + 11 ≤ peak x Open := by
  let i := x/200
  have start : x ≤ iterate (BoostNext.jump base) i base := by
    have q := BoostNext.long SafeBound.large i
    unfold i at *
    omega
  have track (k : Nat) :
      iterate sweep k x ≤ iterate (BoostNext.jump base) (i+k) base := by
    induction k with
    | zero => exact start
    | succ k ih =>
      rw [←Nat.add_assoc,last,last (BoostNext.jump base)]
      have lo : x ≤ iterate sweep k x := iterCount sweepMany (Nat.zero_le k)
      exact (sweepMono ih).trans (sweepJump (by omega))
  have hi : sweep (rate x) ≤ peak x Open := by
    rw [OpenFormula.split (by omega)]
    have upper := BoostNext.play (t:=x) (d:=i+(x/40+1)) (by unfold i; omega)
    have t := track (x/40+1)
    rw [last] at t
    exact (t.trans upper).trans (Nat.le_add_right _ _)
  have a := rateMany x
  have b := taxMany (rate x)
  have c : tax (tax (rate x)) ≤ sweep (rate x) :=
    (iterCount taxMany (show 2 ≤ rate x by omega)).trans (sweepTax _)
  have := SelfPaid.margin (tax (rate x))
  omega

theorem large : 1000 ≤ TREE 3 := by
  have k := SafeBound.lower
  unfold SafeBound.count at k
  omega

theorem funded :
    iterate raise (count + TREE 3 + tax (rate (TREE 3))) (TREE 3) ≤ FourLabels.limit := by
  have pos : 0 < count + TREE 3 + tax (rate (TREE 3)) := by have := large; omega
  obtain ⟨hi,lo⟩ := UpperIter.bound pos (by
    intro h r
    obtain ⟨a,⟨p⟩,k⟩ := r
    exact (UpperShift.realRoom p (SelfPaid.paidMore p (capacity large))).trans k)
  exact (iterMono (g:=raise) (fun e => UpperIter.mono e) _ hi).trans lo

theorem taxGrid {x : Nat} (h : 1 ≤ x) : ∃ j, tax x = score j := by
  obtain ⟨k,r⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ bonus x + x by omega)
  rw [tax,r,last]
  exact ⟨_,rfl⟩

theorem liftGrid {g : Nat → Nat} (ex : ∀ x, x ≤ g x)
    (grid : ∀ {x}, 1 ≤ x → ∃ j, g x = score j) {x : Nat} (h : 1 ≤ x) :
    ∃ j, lift g x = score j := by
  rw [lift,last]
  exact grid (h.trans (iterCount ex (Nat.zero_le _)))

theorem levelGrid (k : Nat) {x : Nat} (h : 1 ≤ x) : ∃ j, level k x = score j := by
  induction k generalizing x with
  | zero => exact taxGrid h
  | succ k ih =>
    exact liftGrid (liftEx (levelMany k)) (liftGrid (levelMany k) ih) h

theorem sweepGrid {x : Nat} (h : 1 ≤ x) : ∃ j, sweep x = score j := by
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le' h
  rw [sweep,e,last]
  exact levelGrid _ ((show 1 ≤ k+1 by omega).trans (iterCount (levelMany _) (Nat.zero_le _)))

theorem rateGrid {x : Nat} (h : 40 ≤ x) : ∃ j, rate x = score j := by
  obtain ⟨k,r⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ x/40 by omega)
  rw [rate,r,last]
  exact sweepGrid ((show 1 ≤ x by omega).trans (iterCount sweepMany (Nat.zero_le _)))

theorem before : tax (rate (TREE 3)) ≤ newHigh := by
  let n := tax (rate (TREE 3))
  have paid : iterate raise (count + TREE 3 + n) (TREE 3) ≤ FourLabels.limit := funded
  rw [show count + TREE 3 + n = n + TREE 3 + count by omega,plus] at paid
  have recovered : iterate raise (n + TREE 3) (TREE 3) ≤ cap count :=
    (UpperIter.recoverMany count (UpperIter.start.trans (UpperIter.many _ _)) paid).1
  have lo : 7 ≤ cap count := by
    have := (UpperIter.start.trans (UpperIter.many _ _)).trans recovered
    omega
  have bound : n ≤ cap count := by
    have := (GoucherRuns.iterGrow raise SelfPaid.rises (n+TREE 3) (TREE 3)).trans recovered
    omega
  obtain ⟨j,eq⟩ := taxGrid ((show 1 ≤ TREE 3 by have := large; omega).trans (rateMany _))
  change tax (rate (TREE 3)) ≤ cap count at bound
  rw [eq] at bound ⊢
  exact Bracket.mono ((Bracket.inverse lo _).mp bound)

theorem constraint : rate (TREE 3) ≤ SelfPaid.high := by
  have h := before
  obtain ⟨j,eq⟩ := rateGrid (show 40 ≤ TREE 3 by have := large; omega)
  rw [eq] at h ⊢
  exact (SelfPaid.exactGrid _).mp h

def reduce (b : Nat) := score (Bracket.last (ClockMath.back rate b))
noncomputable def high := reduce SelfPaid.high
def arithmeticHigh := reduce SelfPaid.arithmeticHigh

theorem rateInv (b x : Nat) : rate x ≤ b ↔ x ≤ ClockMath.back rate b :=
  ClockMath.inverse rateMono (by rfl) rateMany b x

theorem rounded {b : Nat} (h : rate (TREE 3) ≤ b) :
    TREE 3 ≤ reduce b ∧ rate (reduce b) ≤ b := by
  have fit := (rateInv _ _).mp h
  have big : 7 ≤ ClockMath.back rate b := by have := large; omega
  refine ⟨?_,(rateInv _ _).mpr ((Bracket.inverse big _).mpr le_rfl)⟩
  rw [Bracket.formula] at fit ⊢
  exact Bracket.mono ((Bracket.inverse big _).mp fit)

theorem sharp {b : Nat} (h : rate (TREE 3) ≤ b) (j : Nat) :
    rate (score j) ≤ b ↔ score j ≤ reduce b := by
  have fit := (rateInv _ _).mp h
  have big : 7 ≤ ClockMath.back rate b := by have := large; omega
  refine ⟨fun e => Bracket.mono ((Bracket.inverse big _).mp ((rateInv _ _).mp e)),?_⟩
  exact fun le => (rateMono le).trans (rounded h).2

theorem upper : TREE 3 ≤ high := (rounded constraint).1

theorem gap : rate high ≤ SelfPaid.high := (rounded constraint).2

theorem full {x : Nat} (h : 40 ≤ x) : iterate tax x x ≤ rate x :=
  (sweepTax x).trans (iterCount sweepMany (show 1 ≤ x/40 by omega))

theorem once {x : Nat} (h : 40 ≤ x) : tax x ≤ rate x :=
  (iterCount taxMany (show 1 ≤ x by omega)).trans (full h)

theorem double :
    tax (tax (TREE 3)) ≤ newHigh ∧ tax (TREE 3) ≤ SelfPaid.high := by
  have le := once (show 40 ≤ TREE 3 by have := large; omega)
  exact ⟨(taxMono le).trans before,le.trans constraint⟩

theorem repeated : iterate tax high high ≤ SelfPaid.high :=
  (full (by have := large.trans upper; omega)).trans gap

theorem strictRate {x : Nat} (h : 40 ≤ x) : x < rate x := by
  have := once h
  have := SelfPaid.margin x
  omega

theorem strict : high < SelfPaid.high :=
  (strictRate (by have := large.trans upper; omega)).trans_le gap

theorem exactGrid (j : Nat) : rate (score j) ≤ SelfPaid.high ↔ score j ≤ high :=
  sharp constraint j

theorem comparison :
    TREE 3 ≤ high ∧ rate high ≤ SelfPaid.high ∧ high < SelfPaid.high :=
  ⟨upper,gap,strict⟩

theorem arithmetic :
    TREE 3 ≤ high ∧ high ≤ arithmeticHigh ∧
    rate arithmeticHigh ≤ SelfPaid.arithmeticHigh ∧ arithmeticHigh < SelfPaid.arithmeticHigh := by
  have old := SelfPaid.arithmetic.2.1
  have h := constraint.trans old
  have bound : high ≤ arithmeticHigh := (sharp h _).mp (gap.trans old)
  have lo := (large.trans upper).trans bound
  exact ⟨upper,bound,(rounded h).2,(strictRate (by omega)).trans_le (rounded h).2⟩

#print axioms capacity
#print axioms before
#print axioms constraint
#print axioms double
#print axioms repeated
#print axioms exactGrid
#print axioms comparison
#print axioms arithmetic
end TreeThree.DoubleTax
