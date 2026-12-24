import TreeThree.TaxLeapFinal

/-! Specialize TaxLeap.Guard to reserve the one-green tag. The base
marker is instead two bare blue leaves under one green root. -/
namespace TreeThree.ShiftTax
open NativeBranches (Enters constructorLaw graft)
open FundingShapes
open DModel (Limited)
open DGoal (Safe)
open Hyper (Allowed Layer gate stop toGate toStop stopLimited gateAllowed stopAllowed gateStop
  gateLimited gateAvoid noSelf stopAvoid)
open DiagonalNext (spike box Avoid inside avoid noFork noFrame)
open TaxLeap (start chargeFee scale)
open EJ (into)
open EChain (tag)

def pairMark := spike 2 (tag 0)

theorem markerSize : pairMark.nodes.length = 3 := by
  rw [pairMark,DiagonalNext.spikeSize,EChain.tagSize]

theorem limited : Limited pairMark :=
  DiagonalNext.restricted 2 (DModel.limitedTag (by decide))

def Plain := Layer Safe (tag 1)

def Free (t : Bi) := ¬ Enters (tag 1) t

theorem nodeFree {k : Nat} {a : Fin k → Bi} (h : ∀ i, Free (a i)) : Free (graft C a) := by
  intro e
  rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨i,q⟩
  · contradiction
  exact h i q

variable {d : Nat} {a t : Bi} {P : Small.Bi → Prop}

theorem spikeFree (k : Nat) (h : Free t) : Free (spike k t) :=
  nodeFree (fun _ => h)

theorem gateFree (d : Nat) (h : Free t) : Free (gate d t) := by
  cases d with
  | zero => exact h
  | succ d => exact spikeFree _ (spikeFree _ h)

theorem stopFree (d : Nat) (h : Free t) : Free (stop d t) :=
  spikeFree _ (spikeFree _ (gateFree _ h))

structure Valid (d : Nat) (t : Bi) (P : Small.Bi → Prop) : Prop where
  safe : ∀ {X}, P X → Safe X
  keep : ∀ {a X A m}, Allowed d t a → (Free t → Free a) → P X → P A → P (box a m X A)

theorem guarded (d : Nat) : Valid d pairMark Plain := by
  refine ⟨fun x => x.1,?_⟩
  intro a X A m allowed keep x y
  have free : Free pairMark := by
    apply nodeFree
    intro i e
    change Enters (tag 1) (tag 0) at e
    have := EChain.mono e
    rw [EChain.tagSize,EChain.tagSize] at this
    omega
  have part : Free (DiagonalNext.frame a m (SafePair.data X)) := by
    apply nodeFree
    intro i
    rw [DiagonalNext.arms]
    split
    · exact inside x.1 x.2
    exact keep free
  refine ⟨DiagonalNext.good allowed.1 x.1 y.1,?_⟩
  intro e
  have cmp : Enters (tag 1) (fork C (DiagonalNext.frame a m (SafePair.data X)) (SafePair.data A)) :=
    (NativeBranches.exact ..).mpr e
  exact (show Free (fork C (DiagonalNext.frame a m (SafePair.data X)) (SafePair.data A)) by
    apply nodeFree
    intro i
    rcases EJPrelude.twoCases i with rfl|rfl
    · exact part
    exact inside y.1 y.2) cmp

theorem move (h : Valid d t P) : Valid d (stop d t) P := by
  refine ⟨h.safe,?_⟩
  intro a X A m ok f x y
  exact h.keep ⟨ok.1,fun k big u no => ok.2 k big u (stopAvoid big no)⟩ (fun p => f (stopFree d p)) x y

theorem outer (h : Valid (d+1) t P) : Valid d t (Layer P (gate (d+1) t)) := by
  refine ⟨fun x => h.safe x.1,?_⟩
  intro a X A m ok f x y
  have old : Allowed (d+1) t a := ⟨ok.1,fun k big => ok.2 k (by omega)⟩
  refine ⟨h.keep old f x.1 y.1,?_⟩
  have no : ¬ Enters (spike (d+4) t) a := ok.2 (d+4) (by omega) t (noSelf (by omega) _)
  intro e
  exact noFork (by omega : 2 < d+4) (noFrame (by omega) no (inside (h.safe x.1) x.2) m)
    (inside (h.safe y.1) y.2) ((NativeBranches.exact ..).mpr e)

theorem store (h : Valid d t P) (ht : Limited t) {X A}
    (x : Layer P (stop d t) X) (a : Layer P (gate d t) A) :
    Layer P (stop d t) (box (gate d t) 1 X A) := by
  refine ⟨h.keep (gateAllowed d ht) (gateFree d) x.1 a.1,?_⟩
  have no := noSelf (by decide : 0 < 1) (gate d t)
  intro e
  exact noFork (by decide : 2 < 3) (noFrame (by decide) no (inside (h.safe x.1) x.2) 1)
    (inside (h.safe a.1) (avoid a.2 (gateStop d t))) ((NativeBranches.exact ..).mpr e)

open Hyper hiding Valid move outer store
open FundingShapes (Bi)
open GlobalExchange (peak)
open DModel (Limited)
open DGoal (Safe)
open DiagonalNext (Can Fast Chain jump diagUp Avoid times inside avoid contains widen box fee order
  up bill more diag dominant)
open MarkerGrowth (iterate)
open SafeGrowth (gain Low last)
open BoostNext (gainSteps Scheme)

private theorem varying {n e : Nat} {F : Nat → Nat → Nat} {P S : Small.Bi → Prop} {q : FundingShapes.Bi} {feeFn : Nat → Nat}
    (lo : 20 ≤ n) (c : Chain F)
    (p : ∀ {X}, P X → Safe X) (s : ∀ {X}, S X → Safe X)
    (free : ∀ {A}, S A → Avoid q A)
    (keep : ∀ {X A}, P X → S A → P (box q 1 X A))
    (paid : ∀ x, 2*feeFn (diag n F x)+1 ≤ peak (start n+2*feeFn x) S)
    (bigFee : ∀ x, x ≤ feeFn x)
    (fit : q.nodes.length+2+(start n+2*feeFn 0) ≤ e) : Can P e (jump n F) := by
  have scheme : Scheme P S (box q 1) (1*q.nodes.length+2)
      (fun x => start n+2*feeFn x) (diag n F) := by
    refine ⟨fun a b => fee (p a) (s b),keep,?_,?_⟩
    · intro X Y A B hx hy ha hb
      exact order (p hx) (p hy) (s ha) (s hb)
        (inside (s hb) (avoid (free hb) (contains (by decide : 0<1) _)))
    intro x
    have := paid x
    have := bigFee (diag n F x)
    omega
  intro m t pos has
  have cap := scheme.step (diagUp c lo) pos has
  exact cap.trans (FundingTail.peakMono _ (by rw [Nat.one_mul,Nat.add_assoc]; exact Nat.add_le_add_left fit _))

structure Plan (n d : Nat) (P : Small.Bi → Prop) (g : Nat → Nat)
    (t : Bi) (e : Nat) : Prop where
  valid : Valid d t P
  limited : Limited t
  fits : t.nodes.length ≤ 3*e
  pos : 3 ≤ e
  grows : Fast g
  rich : Rich n e g
  seed : n ≤ peak (start n) (Layer P t)
  play : Can (Layer P t) e g

variable {n e d : Nat} {t : Bi} {P : Small.Bi → Prop} {g : Nat → Nat}

theorem first (lo : 20 ≤ n) (h : Plan n 0 P g t e) :
    Can (Layer P (stop 0 t)) (chargeFee n 0 t e) (op n 0 g) := by
  have scheme : Scheme (Layer P (stop 0 t)) (Layer P t) (box t 1)
      (1*t.nodes.length+2) (fun x => start n+e*(x+1)) (bill n g) := by
    refine ⟨fun hx ha => fee (h.valid.safe hx.1) (h.valid.safe ha.1),
      store h.valid h.limited,?_,?_⟩
    · intro X Y A B hx hy ha hb
      exact order (h.valid.safe hx.1) (h.valid.safe hy.1) (h.valid.safe ha.1)
        (h.valid.safe hb.1) (inside (h.valid.safe hb.1)
          (avoid hb.2 (contains (by decide : 0<1) _)))
    intro x
    have large : n ≤ bill n g x := (Nat.le_add_right _ _).trans (gainSteps h.grows.1 lo x)
    have cap := times h.grows h.play lo h.seed (x+1)
    rw [last] at cap
    have paid : e*bill n g x+1 ≤ peak (start n+e*(x+1)) (Layer P t) :=
      (strong lo h.rich _ large).trans cap
    have := Nat.mul_le_mul_right (bill n g x) h.pos
    rw [Nat.mul_succ e (bill n g x)]
    have lower : e ≤ e*(x+1) := Nat.le_mul_of_pos_right e (Nat.succ_pos x)
    omega
  intro m s pos has
  have cap := scheme.step (up h.grows lo) pos has
  exact cap.trans (FundingTail.peakMono _ (by rw [Nat.mul_one,Nat.one_mul,chargeFee,tax,gate,start]; omega))

theorem restrict (h : Plan n (d+1) P g t e) :
    Plan n d (Layer P (gate (d+1) t)) g t e := by
  refine ⟨outer h.valid,h.limited,h.fits,h.pos,h.grows,h.rich,?_,?_⟩
  · exact widen (fun z => ⟨⟨z.1,avoid z.2 (toGate _ _)⟩,z.2⟩) h.seed
  have eq : Layer (Layer P (gate (d+1) t)) t = Layer P t := by
    funext A
    exact propext ⟨fun z => ⟨z.1.1,z.2⟩,fun z => ⟨⟨z.1,avoid z.2 (toGate _ _)⟩,z.2⟩⟩
  rw [eq]
  intro m s pos has
  exact h.play pos has

theorem promote (lo : 21 ≤ n) (bound : d < n) (h : Plan n d P g t e)
    (play : Can (Layer P (stop d t)) (chargeFee n d t e) (op n d g)) :
    Plan n d P (op n d g) (stop d t) (chargeFee n d t e) :=
  ⟨move h.valid,stopLimited d h.limited,
    (roomy _ _ _).trans (Nat.mul_le_mul_left 3 (Nat.le_add_right _ _)),
    (smallTax _ _ _).trans (Nat.le_add_right _ _), fast (by omega) d h.grows,
    richUp (by omega) h.rich h.grows (fun _ hx => advances (by omega) d h.grows hx)
      (scale lo bound h.fits h.pos),
    widen (fun z => ⟨z.1,avoid z.2 (toStop _ _)⟩) h.seed,play⟩

theorem realize (lo : 21 ≤ n) (cut : d < n) (h : Plan n d P g t e) :
    Can (Layer P (stop d t)) (chargeFee n d t e) (op n d g) := by
  induction d generalizing t P e g with
  | zero => exact first (by omega) h
  | succ d ih =>
    let R := Layer P (gate (d+1) t)
    let F := ladder (op n d) g
    have bound : d < n := by omega
    have plans (x : Nat) : ∃ a b, b ≤ e*(2^n)^x ∧ Plan n d R (F x) a b := by
      induction x with
      | zero => exact ⟨t,e,by simp,restrict h⟩
      | succ x step =>
        obtain ⟨a,b,le,z⟩ := step
        refine ⟨stop d a,chargeFee n d a b,?_,promote lo bound z (ih bound z)⟩
        rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm _ (2^n)]
        exact (scale lo bound z.fits z.pos).trans (Nat.mul_le_mul_left _ le)
    have low : 20 ≤ n := by omega
    have c := sound low d h.grows
    rw [op]
    apply varying (S:=R) (q:=gate (d+1) t) (feeFn:=fun x => e*(2^n)^x) low c
      (fun z => h.valid.safe z.1) (fun z => h.valid.safe z.1) (fun z => z.2)
      (store h.valid h.limited)
    · intro x
      obtain ⟨a,b,le,z⟩ := plans x
      have time := times z.grows z.play low z.seed 2
      rw [Nat.mul_comm b] at time
      have large : n ≤ diag n F x :=
        ((Nat.le_add_right _ _).trans (gainSteps (c.1 1).1 low x)).trans (dominant c low x)
      have paid : 2*(e*(2^n)^(diag n F x))+1 ≤ iterate (F x) 2 n :=
        (h.rich _ large).trans (DiagonalNext.taller c (low.trans large) (Nat.zero_le x))
      have play : iterate (F x) 2 n ≤ peak (start n+2*b) R := widen (fun y => y.1) time
      exact paid.trans (play.trans (FundingTail.peakMono _ (by omega)))
    · exact bigFee low (by have := h.pos; omega)
    simp only [chargeFee,start,tax,Nat.pow_zero,Nat.mul_one]
    omega

#print axioms guarded
#print axioms realize
end TreeThree.ShiftTax
