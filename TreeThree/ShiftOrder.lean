import TreeThree.ShiftExchange
import TreeThree.RowUnit
import TreeThree.GreensOrder

/-! Reflection for the marked moves of the two residual games. After
cancelling one common tag, a remaining blue side has a unique possible
target. A pure forest can use a spare tag, which is the reason for the
extra payload on the source of that comparison. -/
namespace TreeThree.ShiftOrder
open NativeBranches FundingShapes
open EJ (Has hasRoot into)
open Shift
open MixedOrder (Fits frameEnter frameMatch larger)
open T5 (arms frame)

variable {n m : Nat} {xs : Fin n → Bi} {ys : Fin m → Bi} {X Y w v : Bi}

theorem single (q : Payload v) (avoid : ¬ Enters (unary B v) Y)
    (clear : ∀ j, ¬ Has (ys j))
    (e : Enters (frame (unary B v) xs) (frame (unary B v) (arms Y ys))) :
    Fits xs (arms Y ys) := by
  apply frameMatch q.size _ e
  intro j
  cases j using Fin.cases with
  | zero => exact avoid
  | succ i => exact fun cmp => clear i (into (hasRoot _) cmp)

theorem plain (q : Payload v) (clear : ∀ j, ¬ Has (ys j))
    (e : Enters (frame (unary B v) xs) (frame (unary B v) (arms v ys))) :
    Fits xs (arms v ys) :=
  single q (fun cmp => q.clear (into (hasRoot _) cmp)) clear e

theorem forget (h : Fits (arms X xs) ys) : Fits xs ys := by
  obtain ⟨f,inj,sub⟩ := h
  exact ⟨fun i => f i.succ,fun _ _ eq => Fin.succ_inj.mp (inj eq),fun i => sub i.succ⟩

theorem skip (h : Fits xs ys) (X : Bi) : Fits xs (arms X ys) := by
  obtain ⟨f,inj,sub⟩ := h
  exact ⟨fun i => (f i).succ,fun _ _ eq => inj (Fin.succ_inj.mp eq),sub⟩

private theorem forced {j : Fin (m+1)} (blue : Has X) (clear : ∀ i, ¬ Has (ys i))
    (e : Enters X (arms Y ys j)) : j = 0 := by
  cases j using Fin.cases with
  | zero => rfl
  | succ i => exact (clear i (into blue e)).elim

theorem head (blue : Has X) (clear : ∀ j, ¬ Has (ys j))
    (h : Fits (arms X xs) (arms Y ys)) : Enters X Y := by
  obtain ⟨f,_,sub⟩ := h
  have a := sub 0
  rw [forced blue clear a] at a
  exact a

/-- Preserve the matching of all green arms and change the blue side. -/
theorem changeSide {U V : Bi} (blue : Has X) (clear : ∀ j, ¬ Has (ys j))
    (h : Fits (arms X xs) (arms Y ys)) (replacement : Enters U V) :
    Fits (arms U xs) (arms V ys) := by
  obtain ⟨f,inj,sub⟩ := h
  have fixed : f 0 = 0 := forced blue clear (sub 0)
  refine ⟨f,inj,?_⟩
  intro i
  cases i using Fin.cases with
  | zero => rw [fixed]; exact replacement
  | succ i =>
    have a := sub i.succ
    cases eq : f i.succ using Fin.cases with
    | zero => exact (i.succ_ne_zero (inj (eq.trans fixed.symm))).elim
    | succ j => rw [eq] at a; exact a

theorem reflect (p : Payload w) (q : Payload v)
    (x y : Mark) (e : Enters (shape v true x) (shape v true y)) :
    Enters (shape w false x) (shape w false y) := by
  cases x with
  | root => exact tag _ _ _
  | plain xs clear =>
    cases y with
    | root => exact (larger q.size (arms v xs) e).elim
    | plain ys pureY => exact frameEnter (MixedOrder.cancel (plain q pureY e)) _
    | side ys pureY Y _ clean =>
      exact frameEnter (forget (single q (clean.avoid q) pureY e)) _
    | twin ys pureY =>
      exact frameEnter (skip ((Spare.paid q.size q.clear clear pureY).mp e) _) _
  | side xs _ X blue clean =>
    cases y with
    | root => exact (larger q.size (arms X xs) e).elim
    | plain ys pureY => exact (q.clear (into blue (head blue pureY (plain q pureY e)))).elim
    | side ys pureY Y _ cleanY => exact frameEnter (single q (cleanY.avoid q) pureY e) _
    | twin ys pureY =>
      have h := (Spare.double q.size (hasRoot _) pureY).mp e
      exact frameEnter (changeSide blue pureY h (Shift.exchange p q blue clean (head blue pureY h))) _
  | twin xs _ =>
    have blue : Has (unary B v) := hasRoot _
    cases y with
    | root => exact (larger q.size (arms (unary B v) xs) e).elim
    | plain ys pureY => exact (q.clear (into blue (head blue pureY (plain q pureY e)))).elim
    | side ys pureY Y _ cleanY =>
      exact (cleanY.avoid q (head blue pureY (single q (cleanY.avoid q) pureY e))).elim
    | twin ys pureY =>
      have h := (Spare.double q.size blue pureY).mp e
      exact frameEnter (changeSide blue pureY h (EChain.self _)) _

private theorem dropBlue (blue : Has X) (clear : ∀ j, ¬ Has (ys j))
    (h : Fits (arms X xs) (arms Y ys)) : Fits xs ys :=
  MixedOrder.cancel (changeSide blue clear h (EChain.self Y))

private theorem tagNotLeaf (q : Payload v) : ¬ Enters (unary B v) (leaf B) := by
  intro e
  have sz : (unary B v).nodes.length ≤ 1 := EChain.mono e
  rw [q.size] at sz
  contradiction

private theorem tagNotParent (q : Payload v) (c : Clean X) :
    ¬ Enters (unary B v) (unary C X) := by
  intro e
  rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨_,dive⟩
  · contradiction
  exact c.avoid q dive

private theorem parentNotLeaf {X : Bi} : ¬ Enters (unary C X) (leaf B) := by
  intro e
  rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨i,_⟩
  · contradiction
  exact i.elim0

private theorem parentNotTag (q : Payload v) (blue : Has X) :
    ¬ Enters (unary C X) (unary B v) := by
  intro e
  rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨_,dive⟩
  · contradiction
  exact q.clear (into blue (into (SevenArms.up X) dive))

/-- A single extra vertex suffices. Match the unique remaining blue arm,
then a green parent may be cancelled or a dummy blue leaf discarded. -/
theorem unitReflectAll (w : Bi) (q : Payload v)
    (x y : Mark) (e : Enters (unitShape v x) (unitShape v y)) :
    Enters (shape w false x) (shape w false y) := by
  cases x with
  | root => exact tag _ _ _
  | plain xs _ =>
    have blue : Has (leaf B) := EChain.self _
    cases y with
    | root => exact (larger q.size (arms (leaf B) xs) e).elim
    | plain ys pureY =>
      exact frameEnter (MixedOrder.cancel (single q (tagNotLeaf q) pureY e)) _
    | side ys pureY Y _ clean =>
      have h := single q (tagNotParent q clean) pureY e
      exact frameEnter (skip (dropBlue blue pureY h) _) _
    | twin ys pureY =>
      have h := (Spare.double q.size (hasRoot _) pureY).mp e
      exact frameEnter (skip (dropBlue blue pureY h) _) _
  | side xs _ X blue _ =>
    have b : Has (unary C X) := into blue (SevenArms.up X)
    cases y with
    | root => exact (larger q.size (arms (unary C X) xs) e).elim
    | plain ys pureY =>
      exact (parentNotLeaf (head b pureY (single q (tagNotLeaf q) pureY e))).elim
    | side ys pureY Y _ clean =>
      have h := single q (tagNotParent q clean) pureY e
      exact frameEnter (changeSide b pureY h (GreensOrder.cancelUnary (head b pureY h))) _
    | twin ys pureY =>
      have h := (Spare.double q.size (hasRoot _) pureY).mp e
      exact (parentNotTag q blue (head b pureY h)).elim
  | twin xs _ =>
    have blue : Has (unary B v) := hasRoot _
    cases y with
    | root => exact (larger q.size (arms (unary B v) xs) e).elim
    | plain ys pureY =>
      exact (tagNotLeaf q (head blue pureY (single q (tagNotLeaf q) pureY e))).elim
    | side ys pureY Y _ clean =>
      have no := tagNotParent q clean
      exact (no (head blue pureY (single q no pureY e))).elim
    | twin ys pureY =>
      have h := (Spare.double q.size blue pureY).mp e
      exact frameEnter (changeSide blue pureY h (EChain.self _)) _

theorem unitReflect (_p : Payload w) (q : Payload v)
    (x y : Mark) (e : Enters (unitShape v x) (unitShape v y)) :
    Enters (shape w false x) (shape w false y) :=
  unitReflectAll w q x y e

#print axioms unitReflectAll
#print axioms unitReflect
#print axioms changeSide
#print axioms reflect
end TreeThree.ShiftOrder
