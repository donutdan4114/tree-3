import TreeThree.HyperMath
import TreeThree.HyperCost
import TreeThree.HyperBudget

/-! Realizing a hierarchy of replays with an arity bound determined
by the seed. Keeping a nested forbidden marker lets each side replay
make progress without ever acquiring its outer marker. -/
namespace TreeThree.Hyper
open FundingShapes (Bi)
open GlobalExchange (peak)
open DModel (Limited)
open DGoal (Safe)
open DiagonalNext (Can Fast times varying inside avoid contains widen box fee order
  up bill more diag dominant)
open MarkerGrowth (iterate)
open SafeGrowth (gain Low last)
open BoostNext (gainSteps Scheme)

structure Plan (n d : Nat) (P : Small.Bi → Prop) (g : Nat → Nat)
    (t : Bi) (e : Nat) : Prop where
  valid : Valid d t P
  limited : Limited t
  fits : t.nodes.length ≤ 3*e
  pos : 3 ≤ e
  grows : Fast g
  rich : Rich n e g
  seed : n ≤ peak 8 (Layer P t)
  play : Can (Layer P t) e g

variable {n e d : Nat} {t : Bi} {P : Small.Bi → Prop} {g : Nat → Nat}

theorem first (lo : 20 ≤ n) (h : Plan n 0 P g t e) :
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

theorem promote (lo : 20 ≤ n) (bound : d ≤ n) (h : Plan n d P g t e)
    (play : Can (Layer P (stop d t)) (tax d t e) (op n d g)) :
    Plan n d P (op n d g) (stop d t) (tax d t e) :=
  ⟨move h.valid,stopLimited d h.limited,roomy _ _ _,smallTax _ _ _,fast lo d h.grows,
    richUp lo h.rich h.grows (fun _ hx => advances lo d h.grows hx)
      (scalable lo bound h.fits h.pos),
    widen (fun z => ⟨z.1,avoid z.2 (toStop _ _)⟩) h.seed,play⟩

theorem realize (lo : 20 ≤ n) (cut : d ≤ n) (h : Plan n d P g t e) :
    Can (Layer P (stop d t)) (tax d t e) (op n d g) := by
  induction d generalizing t P e g with
  | zero => exact first lo h
  | succ d ih =>
    let R := Layer P (gate (d+1) t)
    let F := ladder (op n d) g
    have bound : d ≤ n := by omega
    have plans (x : Nat) : ∃ a b, b ≤ e*(2^n)^x ∧ Plan n d R (F x) a b := by
      induction x with
      | zero => exact ⟨t,e,by simp,restrict h⟩
      | succ x step =>
        obtain ⟨a,b,le,z⟩ := step
        refine ⟨stop d a,tax d a b,?_,promote lo bound z (ih bound z)⟩
        rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm _ (2^n)]
        exact (scalable lo bound z.fits z.pos).trans (Nat.mul_le_mul_left _ le)
    have c := sound lo d h.grows
    rw [op]
    apply varying (S:=R) (q:=gate (d+1) t) (feeFn:=fun x => e*(2^n)^x) lo c
      (fun z => h.valid.safe z.1) (fun z => h.valid.safe z.1) (fun z => z.2)
      (store h.valid h.limited)
    · intro x
      obtain ⟨a,b,le,z⟩ := plans x
      have time := times z.grows z.play lo z.seed 2
      rw [Nat.mul_comm b] at time
      have large : n ≤ diag n F x :=
        ((Nat.le_add_right _ _).trans (gainSteps (c.1 1).1 lo x)).trans (dominant c lo x)
      have paid : 2*(e*(2^n)^(diag n F x))+1 ≤ iterate (F x) 2 n :=
        (h.rich _ large).trans (DiagonalNext.taller c (lo.trans large) (Nat.zero_le x))
      have play : iterate (F x) 2 n ≤ peak (8+2*b) R := widen (fun y => y.1) time
      exact paid.trans (play.trans (FundingTail.peakMono _ (by omega)))
    · exact bigFee lo (by have := h.pos; omega)
    simp only [tax,Nat.pow_zero,Nat.mul_one]
    omega

theorem global (lo : 20 ≤ n) (base : n ≤ peak 8 Low) (cut : d ≤ n) (r : Nat) :
    iterate (op n d gain) r n ≤ peak (8+tax d (EChain.tag 2) 3*r) Safe := by
  have h : Plan n d Safe gain (EChain.tag 2) 3 :=
    ⟨initial _ _,DModel.limitedTag (Nat.le_refl _),by rw [EChain.tagSize]; decide,
      Nat.le_refl _,gainFast,seedRich lo,base,fun pos has => SafeGrowth.liftLow pos has⟩
  have z := promote lo cut h (realize lo cut h)
  exact widen (fun y => y.1) (times z.grows z.play lo z.seed r)

#print axioms first
#print axioms restrict
#print axioms promote
#print axioms realize
#print axioms global
end TreeThree.Hyper
