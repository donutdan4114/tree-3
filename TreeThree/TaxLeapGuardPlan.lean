import TreeThree.TaxLeapGuard

/-! Run the variable-depth construction entirely within Low.
We use the same replay as TaxLeapPlan with strengthened marker
invariants at each promotion and a singleton for the initial seed. -/
namespace TreeThree.TaxLeap.Guard
open TreeResearch GlobalExchange GoucherRuns SafePair
open MarkerGrowth (iterate)
open NativeBranches (real Enters)
open NativeAddresses (present)
open SafeGrowth (Low gain replay rise strict)

def Bare := Hyper.Layer Low (EChain.tag 1)

theorem bareWrap {T : Small.Bi} (a : Bare T) (U : Tree 1) : Bare (wrap T U) := by
  refine ⟨SafeGrowth.lowWrap a.1 _,?_⟩
  intro e
  have cmp : Enters (EChain.tag 1) (pair (data T) (present U)) :=
    (NativeBranches.exact ..).mpr e
  rcases (NativeBranches.constructorLaw ..).mp cmp with ⟨bad,_⟩|⟨i,k⟩
  · contradiction
  rcases EJPrelude.twoCases i with rfl|rfl
  · change Enters (EChain.tag 1) (data T) at k
    obtain ⟨f⟩ := (NativeBranches.exact ..).mp k
    obtain ⟨g⟩ := (DModel.original a.1.1.1.1).2
    exact a.2 ⟨g.comp f⟩
  change Enters (EChain.tag 1) (FundingShapes.pureC (present U)) at k
  obtain ⟨f⟩ := (NativeBranches.exact ..).mp k
  have bad : FundingShapes.C = FundingShapes.B := f.label (0 : Fin 2)
  contradiction

theorem liftBare {n t : Nat} (pos : 0 < n) (h : n ≤ peak t Bare) :
    gain n ≤ peak (t+3) Bare := by
  obtain ⟨xs,ok,all,len⟩ := (peakSpec t Bare).1
  obtain ⟨ys,play,more,tr⟩ := replay (k:=t+3) (x:=1) ok
    (fun T m => (all T m).1.1) (by decide) (by omega)
  have hi := (peakSpec (t+3) Bare).2 ys play (by
    intro Y m
    obtain ⟨T,v,U,rfl⟩ := tr Y m
    exact bareWrap (all T v) U)
  have enough : gain xs.length ≤ ys.length := more (by intro e; rw [e] at len; simp at len; omega)
  rcases Nat.eq_or_lt_of_le (show n ≤ xs.length by omega) with e|lt
  · rw [e]; exact enough.trans hi
  exact (strict lt).le.trans (enough.trans hi)

theorem singleton : 1 ≤ peak 8 Bare := by
  let z := real (EChain.tag 0)
  have hp : DGoal.Safe z := DModel.safe (EChain.self _) (DModel.limitedTag (by decide))
  have free (k : Nat) (hk : 0 < k) : DiagonalNext.Avoid (EChain.tag k) z := by
    intro e
    have := EChain.mono ((NativeBranches.exact ..).mpr e)
    rw [EChain.tagSize,EChain.tagSize] at this
    omega
  have p : Bare z := ⟨⟨hp,free 2 (by decide)⟩,free 1 (by decide)⟩
  exact (peakSpec 8 Bare).2 [z] ⟨by decide,by simp,trivial⟩ (by intro T h; simp at h; exact h.symm ▸ p)

theorem supply (n : Nat) : n ≤ peak (start n) Bare := by
  suffices n+1 ≤ peak (start n) Bare by omega
  induction n with
  | zero => exact singleton
  | succ n ih =>
    rw [show start (n+1)=start n + 3 by unfold start; omega]
    exact (rise _).trans_le (liftBare (by omega) ih)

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

theorem global (lo : 21 ≤ n) (cut : d < n) (r : Nat) :
    iterate (op n d gain) r n ≤ peak (start n+chargeFee n d (EChain.tag 1) 3*r) Low := by
  have h : Plan n d Low gain (EChain.tag 1) 3 :=
    ⟨guarded _,DModel.limitedTag (by decide),by rw [EChain.tagSize]; decide,
      Nat.le_refl _,gainFast,seedRich (by omega),supply n,fun pos has => liftBare pos has⟩
  have z := promote lo cut h (realize lo cut h)
  exact widen (fun y => y.1) (times z.grows z.play (by omega) z.seed r)


#print axioms bareWrap
#print axioms supply
#print axioms global
end TreeThree.TaxLeap.Guard
