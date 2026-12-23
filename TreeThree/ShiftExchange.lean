import TreeThree.RowShift

/-! The two tags have the same blue-containing proper subtrees
among trees avoiding both four-vertex choices. -/
namespace TreeThree.Shift
open NativeBranches FundingShapes EJ
open DModel (raw view)
open T5 (Setup)

variable {w v X : Bi}

private theorem proper {p q : Small.Bi} {a y : Bi}
    (s : Setup p q a (unary B w) y) (which : p = DGoal.F ∨ p = DGoal.L)
    (qClear : Payload v) (blue : Has X)
    (g : T5.Good a X) (e : Enters X (unary B v)) :
    Enters X (unary B w) := by
  have el := T5Short.eligible s blue g
  have h := (NativeBranches.exact ..).mpr (DModel.original el.1).1
  have k := (NativeBranches.exact ..).mpr (DModel.original el.1).2
  generalize view (real X) = x at h k
  cases x with
  | bare => exact into h s.blue
  | blue T clear =>
    apply into h
    apply SixClass.smallBlue s which clear
    · exact fun f => el.2 (ProfileTrees.law.trans f ((NativeBranches.exact ..).mp k))
    intro f
    have n := EChain.mono (into f (into k e))
    rw [s.long,qClear.size] at n
    omega
  | one xs =>
    rw [raw] at k
    rcases (constructorLaw ..).mp (into k e) with ⟨bad,_⟩|⟨_,d⟩
    · contradiction
    exact (qClear.clear (into blue (into h d))).elim

theorem exchange (p : Payload w) (q : Payload v) (blue : Has X)
    (c : Clean X) (e : Enters X (unary B v)) : Enters X (unary B w) := by
  rcases p with rfl|rfl
  · exact proper T5.chain (.inl rfl) q blue c.1 e
  exact proper T5.stars (.inr rfl) q blue c.2 e

#print axioms exchange
end TreeThree.Shift
