import TreeThree.WeakBlock
import TreeThree.TrioPrune

/-! Three positions after the first singleton. -/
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

def low (X Y : Bi) := arms (leaf C) (two X Y)
def last (X : Bi) := low (leaf C) X
def raise3 (X : Bi) := unary C (high X)

theorem twoPlain (c : ¬Has X) (d : ¬Has Y) (i) : ¬ Has (two X Y i) := by
  rcases EJPrelude.twoCases i with rfl|rfl
  · exact c
  exact d

theorem lowPlain (c : ¬Has X) (d : ¬Has Y) : Plain (low X Y) :=
  EightGreen.greenArms (twoPlain c d)

theorem lowSize (s : Payload w) (X Y : Bi) :
    (root w (low X Y)).nodes.length = 6 + X.nodes.length + Y.nodes.length := by
  rw [rootSize s]
  change 5 + (1 + X.nodes.length + Y.nodes.length) = _
  omega

theorem lastSize (s : Payload w) (X : Bi) :
    (root w (last X)).nodes.length = 7 + X.nodes.length := by
  rw [last,lowSize s]; rfl

theorem splitLow {L R : Bi} (h : Fits (low A D) (low L R)) :
    (Enters A L ∧ Enters D R) ∨ (Enters A R ∧ Enters D L) := by
  obtain ⟨f,inj,sub⟩ := MixedOrder.cancel (z:=leaf C) (xs:=two A D) (ys:=two L R) h
  have ne : f 0 ≠ f 1 := fun e => absurd (inj e) (by decide)
  have x := sub 0
  have y := sub 1
  rcases (by decide : ∀ i j : Fin 2, i ≠ j → (i=0 ∧ j=1) ∨ (i=1 ∧ j=0)) _ _ ne with
    ⟨u,v⟩|⟨u,v⟩ <;> rw [u] at x <;> rw [v] at y
  · exact .inl ⟨x,y⟩
  exact .inr ⟨x,y⟩

theorem selfLow (e : Enters A X) (d : Enters D Y) : Fits (low A D) (low X Y) := by
  refine Eleven.Pack.put (EChain.self _) (Eleven.Pack.put e ?_)
  exact ⟨id,Function.injective_id,fun _ => d⟩

theorem strip {L R : Bi} (e : Fits (low X L) (low X R)) : Enters L R :=
  (MixedOrder.cancel (MixedOrder.cancel e)).choose_spec.2 0

theorem liftOne (e : Enters A X) : Enters (unary C A) (unary C X) :=
  SevenArms.rise (xs:=fun _ : Fin 1 => X) (i:=0) e

theorem liftTwo (e : Enters A X) : Enters (high A) (high X) := liftOne (liftOne e)

theorem lowerTwo (e : Enters (high A) (high X)) : Enters A X :=
  GreensOrder.cancelUnary (GreensOrder.cancelUnary e)

theorem lowerThree (e : Enters (raise3 A) (raise3 X)) : Enters A X :=
  lowerTwo (GreensOrder.cancelUnary e)

theorem rsize (X : Bi) : (raise3 X).nodes.length = X.nodes.length + 3 := by
  rw [raise3,T5.unarySize,highSize]

theorem rc (c : ¬Has X) : ¬ Has (raise3 X) := upGreen (highGreen c)

theorem noDown (e : Enters A X) (m : Enters (raise3 X) (high A)) : False := by
  have := EChain.mono e
  have h := EChain.mono m
  rw [rsize,highSize] at h
  omega

theorem noPack {us : Fin n → Bi} (avoid : ∀ i, ¬ Enters A (us i))
    (e : Enters (high A) (frame A us)) : False := Eleven.Pack.noTag avoid e

end TreeThree.Trio
