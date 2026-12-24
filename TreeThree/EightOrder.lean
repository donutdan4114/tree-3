import TreeThree.EightImage

/-! Every embedding between replay images induces an embedding
between the originals, irrespective of the order of marked moves. -/
namespace TreeThree.Eight
open NativeBranches FundingShapes EJ
open T5 (Setup pair frame)
open Small (E)
variable {p q : Small.Bi} {w K a y A : Bi}

theorem tagged (f : Frame (unary B w) K) : Enters (unary B w) f.orig := by
  rw [Frame.orig]
  cases f.side <;> exact MixedOrder.main _

theorem fee (sz : K.nodes.length = 3) (zt : (unary B w).nodes.length = 4)
    (i : Item w K) : i.after.nodes.length ≤ i.before.nodes.length + 6 := by
  cases i with
  | low => rw [Item.after,Item.before,MixedLow.size]; omega
  | bare => rw [Item.after,Item.before,T5Wide.pairSize zt]; omega
  | high f =>
    rw [Item.after,Item.before,T5Wide.pairSize zt]
    have := Frame.size sz zt f
    omega

theorem separate (s : Setup p q a (unary B w) y) (r : Shift.Payload w)
    (sz : K.nodes.length = 3) (i : Item w K) (m : A ∈ T5Wide.front (unary B w) y) :
    ¬ Enters A i.after := by
  cases i with
  | low X _ c => exact fun h => MixedLow.avoid s (c.avoid r) (into (T5Wide.casesFront s m).2.1 h)
  | bare => exact T5Wide.separate s m (tiny sz s.size)
  | high f => exact T5Wide.separate s m (Frame.avoid sz s.size f)

theorem reflect (s : Setup p q a (unary B w) y) (r : Shift.Payload w)
    (sz : K.nodes.length = 3) {i j : Item w K}
    (cmp : Enters i.after j.after) : Enters i.before j.before := by
  cases i with
  | low X blue _ =>
    cases j with
    | low => exact MixedLow.reflect cmp
    | bare =>
      rcases divePair cmp with e|e
      · exact (tooBig blue s.size.le e).elim
      exact (tooBig blue (X:=K) (by omega) e).elim
    | high f =>
      rcases divePair cmp with e|e
      · exact (tooBig blue s.size.le e).elim
      exact reach sz blue f e
  | bare =>
    cases j with
    | low X _ c => exact (MixedLow.avoid s (c.avoid r) (into (T5Wide.pairMark _ _) cmp)).elim
    | bare => exact EChain.self _
    | high f => exact tagged f
  | high f =>
    cases j with
    | low X _ c => exact (MixedLow.avoid s (c.avoid r) (into (T5Wide.pairMark _ _) cmp)).elim
    | bare =>
      have e := EChain.mono (T5Wide.pairOrder s.size (tiny sz s.size) cmp)
      have := Frame.large sz f
      omega
    | high g => exact Frame.reflect sz (T5Wide.pairOrder s.size (Frame.avoid sz s.size g) cmp)

#print axioms fee
#print axioms separate
#print axioms reflect
end TreeThree.Eight
