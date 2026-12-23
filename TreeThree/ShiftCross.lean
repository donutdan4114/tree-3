import TreeThree.RowUnit
import TreeThree.ShiftExchange

/-! An arm containing blue cannot use the plain green forest. In
a comparison with a marked code it must enter the full tag or the
additional distinguished arm, including after a dive. -/
namespace TreeThree.ShiftCross
open NativeBranches FundingShapes EJ
open T5 (arms frame)
open Shift (Mark Payload Clean shape unitShape exchange)

variable {w v A X z : Bi} {m n : Nat} {xs : Fin n → Bi} {ys : Fin m → Bi}

private theorem land (i : Fin m) (blue : Has (ys i)) (clear : ∀ j, ¬ Has (xs j))
    (e : Enters (graft C ys) (frame z (arms X xs))) :
    Enters (ys i) z ∨ Enters (ys i) X := by
  have arm {k : Fin (n+1+1)} (h : Enters (ys i) (arms z (arms X xs) k)) :
      Enters (ys i) z ∨ Enters (ys i) X := by
    cases k using Fin.cases with
    | zero => exact .inl h
    | succ j =>
      cases j using Fin.cases with
      | zero => exact .inr h
      | succ t => exact (clear t (into blue h)).elim
  rcases (constructorLaw ..).mp e with ⟨_,_,_,sub⟩|⟨j,dive⟩
  · exact arm (sub i)
  exact arm (into (rootChild i) dive)

theorem cross (p : Payload w) (q : Payload v) (blue : Has A) (c : Clean A)
    (x : Mark) (e : Enters (unary C A) (unitShape v x)) : Enters A (shape w false x) := by
  have tag (h : Enters A (unary B v)) : Enters A (shape w false x) :=
    into (exchange p q blue c h) (Shift.tag _ _ _)
  cases x with
  | root => exact tag (into (SevenArms.up A) e)
  | plain xs clear =>
    rcases land (ys:=fun _ : Fin 1 => A) (z:=unary B v) (X:=leaf B) 0 blue clear e with h|h
    · exact tag h
    exact tag (into h (hasRoot _))
  | side xs clear X _ _ =>
    rcases land (ys:=fun _ : Fin 1 => A) (z:=unary B v) (X:=unary C X) 0 blue clear e with h|h
    · exact tag h
    exact into h (SevenArms.rise (xs:=arms (unary B w) (arms X xs))
      (i:=Fin.succ 0) (EChain.self X))
  | twin xs clear =>
    exact (land (ys:=fun _ : Fin 1 => A) (z:=unary B v) (X:=unary B v) 0 blue clear e).elim tag tag

theorem paidCross (p : Payload w) (q : Payload v) (blue : Has A) (c : Clean A)
    (x : Mark) (e : Enters (Greens.low A) (shape v true x)) : Enters A (shape w false x) := by
  have tag (h : Enters A (unary B v)) : Enters A (shape w false x) :=
    into (exchange p q blue c h) (Shift.tag _ _ _)
  cases x with
  | root => exact tag (into (GreensLow.insert A) e)
  | plain xs clear =>
    rcases land (ys:=arms (leaf B) (fun _ : Fin 1 => A))
      (z:=unary B v) (X:=v) 1 blue clear e with h|h
    · exact tag h
    exact (q.clear (into blue h)).elim
  | side xs clear X _ _ =>
    rcases land (ys:=arms (leaf B) (fun _ : Fin 1 => A))
      (z:=unary B v) (X:=X) 1 blue clear e with h|h
    · exact tag h
    exact into h (rootChild (a:=arms (unary B w) (arms X xs)) (Fin.succ 0))
  | twin xs clear =>
    exact (land (ys:=arms (leaf B) (fun _ : Fin 1 => A))
      (z:=unary B v) (X:=unary B v) 1 blue clear e).elim tag tag

#print axioms cross
#print axioms paidCross
end TreeThree.ShiftCross
