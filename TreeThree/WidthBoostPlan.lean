import TreeThree.SafeSeed
import TreeThree.HyperPlay

/-! Starting a replay from a later clock. Prepay the time shift n at each
level so the next side game may start from the larger seed. -/
namespace TreeThree.WidthBoost
open Hyper
open FundingShapes (Bi)
open GlobalExchange (peak)
open DModel (Limited)
open DGoal (Safe)
open DiagonalNext (Can Fast times varying inside avoid contains widen box fee order
  up bill more diag dominant)
open MarkerGrowth (iterate)
open SafeGrowth (gain Low last)
open BoostNext (gainSteps Scheme)

structure Delayed (n d : Nat) (P : Small.Bi → Prop) (g : Nat → Nat)
    (t : Bi) (e : Nat) : Prop where
  valid : Valid d t P
  limited : Limited t
  fits : t.nodes.length ≤ 3*e
  pos : 3 ≤ e
  grows : Fast g
  rich : Rich n e g
  prepaid : n ≤ e
  seed : n ≤ peak (8+n) (Layer P t)
  play : Can (Layer P t) (e-n) g

variable {n e d : Nat} {t : Bi} {P : Small.Bi → Prop} {g : Nat → Nat}

theorem baseStep (lo : 20 ≤ n) (h : Delayed n 0 P g t e) :
    Can (Layer P (stop 0 t)) (tax 0 t e) (op n 0 g) := by
  have scheme : Scheme (Layer P (stop 0 t)) (Layer P t) (box t 1)
      (1*t.nodes.length+2) (fun x => 8+e*(x+1)) (bill n g) := by
    refine ⟨fun hx ha => fee (h.valid.safe hx.1) (h.valid.safe ha.1),
      store h.valid h.limited,?_,?_⟩
    · intro X Y A B hx hy ha hb
      exact order (h.valid.safe hx.1) (h.valid.safe hy.1) (h.valid.safe ha.1)
        (h.valid.safe hb.1) (inside (h.valid.safe hb.1)
          (avoid hb.2 (contains (by decide : 0<1) _)))
    intro x
    have large : n ≤ bill n g x := (Nat.le_add_right _ _).trans (gainSteps h.grows.1 lo x)
    have cap := times h.grows h.play lo h.seed (x+1)
    have budget : 8+n+(e-n)*(x+1) ≤ 8+e*(x+1) := by
      rw [Nat.mul_succ,Nat.mul_succ]
      have := Nat.mul_le_mul_right x (Nat.sub_le e n)
      have := h.prepaid
      omega
    have cap := cap.trans (FundingTail.peakMono _ budget)
    rw [last] at cap
    have paid : e*bill n g x+1 ≤ peak (8+e*(x+1)) (Layer P t) :=
      (strong lo h.rich _ large).trans cap
    have := Nat.mul_le_mul_right (bill n g x) h.pos
    rw [Nat.mul_succ e (bill n g x)]
    have lower : e ≤ e*(x+1) := Nat.le_mul_of_pos_right e (Nat.succ_pos x)
    omega
  intro m s pos has
  have cap := scheme.step (up h.grows lo) pos has
  exact cap.trans (FundingTail.peakMono _ (by rw [Nat.mul_one,Nat.one_mul,tax,gate]; omega))

theorem restrict (h : Delayed n (d+1) P g t e) :
    Delayed n d (Layer P (gate (d+1) t)) g t e := by
  refine ⟨outer h.valid,h.limited,h.fits,h.pos,h.grows,h.rich,h.prepaid,?_,?_⟩
  · exact widen (fun z => ⟨⟨z.1,avoid z.2 (toGate _ _)⟩,z.2⟩) h.seed
  have eq : Layer (Layer P (gate (d+1) t)) t = Layer P t := by
    funext A
    exact propext ⟨fun z => ⟨z.1.1,z.2⟩,fun z => ⟨⟨z.1,avoid z.2 (toGate _ _)⟩,z.2⟩⟩
  rw [eq]
  intro m s pos has
  exact h.play pos has

theorem delayedPrice (lo : 21 ≤ n) (bound : d < n) (h : Delayed n d P g t e) :
    n + tax d t e ≤ 2^n * e := by
  have cap := scalable (n:=n-1) (by omega) (by omega : d ≤ n-1) h.fits h.pos
  have le := h.prepaid.trans (Nat.le_mul_of_pos_left e (show 0 < 2^(n-1) from Nat.pow_pos (by decide)))
  rw [show 2^n = 2^(n-1)*2 by rw [←Nat.pow_succ,show (n-1).succ=n by omega],
    Nat.mul_comm _ 2,Nat.mul_assoc]
  omega

theorem promote (lo : 21 ≤ n) (bound : d < n) (h : Delayed n d P g t e)
    (play : Can (Layer P (stop d t)) (tax d t e) (op n d g)) :
    Delayed n d P (op n d g) (stop d t) (n+tax d t e) := by
  have small : 20 ≤ n := by omega
  refine ⟨move h.valid,stopLimited d h.limited,?_,?_,fast small d h.grows,
    richUp small h.rich h.grows (fun _ hx => advances small d h.grows hx)
      (delayedPrice lo bound h),Nat.le_add_right _ _,
    widen (fun z => ⟨z.1,avoid z.2 (toStop _ _)⟩) h.seed,?_⟩
  · have := roomy d t e
    omega
  · have := smallTax d t e
    omega
  rw [Nat.add_sub_cancel_left]
  exact play

theorem realize (largeSeed : 21 ≤ n) (cut : d < n) (h : Delayed n d P g t e) :
    Can (Layer P (stop d t)) (tax d t e) (op n d g) := by
  have lo : 20 ≤ n := by omega
  induction d generalizing t P e g with
  | zero => intro m s a b; exact baseStep lo h a b
  | succ d ih =>
    let R := Layer P (gate (d+1) t)
    let F := ladder (op n d) g
    have bound : d < n := by omega
    have plans (x : Nat) : ∃ a b, b ≤ e*(2^n)^x ∧ Delayed n d R (F x) a b := by
      induction x with
      | zero => exact ⟨t,e,by simp,restrict h⟩
      | succ x step =>
        obtain ⟨a,b,le,z⟩ := step
        refine ⟨stop d a,n+tax d a b,?_,promote largeSeed bound z (ih bound z)⟩
        rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm _ (2^n)]
        exact (delayedPrice largeSeed bound z).trans (Nat.mul_le_mul_left _ le)
    have c := sound lo d h.grows
    rw [op]
    apply varying (S:=R) (q:=gate (d+1) t) (feeFn:=fun x => e*(2^n)^x) lo c
      (fun z => h.valid.safe z.1) (fun z => h.valid.safe z.1) (fun z => z.2)
      (store h.valid h.limited)
    · intro x
      obtain ⟨a,b,le,z⟩ := plans x
      have time := times z.grows z.play lo z.seed 2
      have budget : 8+n+(b-n)*2 ≤ 8+2*b := by have := z.prepaid; omega
      have time := time.trans (FundingTail.peakMono _ budget)
      have large : n ≤ diag n F x :=
        ((Nat.le_add_right _ _).trans (gainSteps (c.1 1).1 lo x)).trans (dominant c lo x)
      have paid : 2*(e*(2^n)^(diag n F x))+1 ≤ iterate (F x) 2 n :=
        (h.rich _ large).trans (DiagonalNext.taller c (lo.trans large) (Nat.zero_le x))
      have play : iterate (F x) 2 n ≤ peak (8+2*b) R := widen (fun y => y.1) time
      exact paid.trans (play.trans (FundingTail.peakMono _ (by omega)))
    · exact bigFee lo (by have := h.pos; omega)
    simp only [tax,Nat.pow_zero,Nat.mul_one]
    omega

open SafeGrowth (gainWeak)
open GoucherRuns (weak)

theorem initialRich (lo : 20 ≤ n) : Rich n (n+3) gain := by
  intro x hx
  have square (y : Nat) (hy : 20 ≤ y) : y*y + (y+4) ≤ 2^(y-1) := by
    induction y,hy using Nat.le_induction with
    | base => decide
    | succ y hy ih =>
      have := Nat.mul_le_mul_right y hy
      rw [show y+1-1 = y-1+1 by omega,Nat.pow_succ,Nat.mul_succ,Nat.succ_mul]
      omega
  have lg : n*x + (x+4) ≤ 2^(x-1) :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right x hx) _).trans (square x (by omega))
  have lower := (Spine.weakExp (x-1) (by omega)).trans (gainWeak _ (by omega))
  have scale := Nat.pow_le_pow_right (by decide : 0 < 2) (lg.trans lower)
  rw [Nat.pow_add,Nat.pow_mul] at scale
  have upper := Spine.weakExp (gain (x-1)) (by omega)
  have eq : weak (gain (x-1)) = gain x := by
    conv => rhs; rw [gain,show x=x-1+1 by omega,last]
    rfl
  rw [eq] at upper
  have pos : 1 ≤ (2^n)^x := Nat.one_le_pow _ _ (Nat.pow_pos (by decide))
  have high := scale.trans upper
  have small : 2*(n+3)+1 ≤ 2^(x+4) := by
    rw [Nat.pow_add]
    have : x < 2^x := Nat.lt_two_pow_self
    omega
  have le := Nat.mul_le_mul_left ((2^n)^x) small
  rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,Nat.mul_comm _ 2,Nat.mul_assoc,
    Nat.mul_comm _ (n+3)] at le
  omega

theorem global (lo : 21 ≤ n) (base : n ≤ peak (8+n) Low) (cut : d < n) (r : Nat) :
    iterate (op n d gain) r n ≤ peak (8+n+tax d (EChain.tag 2) (n+3)*r) Safe := by
  have h : Delayed n d Safe gain (EChain.tag 2) (n+3) := by
    refine ⟨initial _ _,DModel.limitedTag (Nat.le_refl _),?_,by omega,gainFast,
      initialRich (by omega),by omega,base,?_⟩
    · rw [EChain.tagSize]
      omega
    rw [Nat.add_sub_cancel_left]
    exact fun pos has => SafeGrowth.liftLow pos has
  have z := promote lo cut h (realize lo cut h)
  have cap := times z.grows z.play (by omega) z.seed r
  rw [Nat.add_sub_cancel_left] at cap
  exact widen (fun y => y.1) cap

theorem seed (lo : 21 ≤ n) : n ≤ peak (8+n) Low := by
  have a := SafeGrowth.paid SafeSeed.large SafeSeed.seed (n/3-1)
  have b := SafeGrowth.pays SafeSeed.large (n/3-1)
  exact (Nat.le_trans (by omega) a).trans (FundingTail.peakMono _ (by omega))

#print axioms seed
#print axioms global
end TreeThree.WidthBoost
