import TreeThree.TwinRows

/-! An affordable marked phase is forced in every optimal history.
The first unmarked tree spends its entire turn budget because all
unmarked trees admit one more green parent. -/
namespace TreeThree.TwinSorted
open TreeResearch NativeBranches FundingShapes EJ
open GlobalExchange (Affordable Outside peak)
open Phase (Best Extends Spends)
open NineQuad (Remain)
open TwinRows (Inside)
open DGoal (Safe)
open DModel (raw view)

variable {p Y : Small.Bi} {w : Bi} {xs : List Small.Bi}

theorem extendsSafe : Extends Safe := by
  intro X safe
  have ok := safe.1.1
  have c : Shift.Clean (raw (view X)) :=
    ⟨SixCode.pull T5.stars.require safe.1,SixCode.pull T5.chain.require ⟨ok,safe.2⟩⟩
  have raised := ShiftGood.unitClean c
  have mark := into (DModel.mark ok) (SevenArms.up _)
  refine ⟨real (unary C (raw (view X))),
    ⟨T5Short.eligible T5.chain mark raised.1,(T5Short.eligible T5.stars mark raised.2).2⟩,?_,?_⟩
  · exact (T5.unarySize _).trans (congrArg (·+1) (DModel.size ok))
  exact ProfileTrees.law.trans (DModel.original ok).1
    ((NativeBranches.exact ..).mp (SevenArms.up _))

theorem sorted (r : Shift.Order p Y w) {t : Nat}
    (h : Affordable t (Remain p Y w .twin) (Inside w))
    (opt : Best t (Remain p Y w .twin) xs) :
    ∃ pre tail, xs = pre ++ tail ∧ Best t (Outside (Remain p Y w .twin) (Inside w)) pre ∧
      Best (t + peak t (Outside (Remain p Y w .twin) (Inside w))) Safe tail ∧
      Spends (t + peak t (Outside (Remain p Y w .twin) (Inside w))) tail := by
  have extend : Extends (GlobalExchange.Inside (Remain p Y w .twin) (Inside w)) := by
    rw [TwinRows.inside r]
    exact extendsSafe
  have split := Phase.separate (TwinRows.ideal w) h extend opt
  rw [TwinRows.inside r] at split
  exact split

theorem join (r : Shift.Order p Y w) {t : Nat}
    (h : Affordable t (Remain p Y w .twin) (Inside w))
    {pre tail : List Small.Bi}
    (first : Best t (Outside (Remain p Y w .twin) (Inside w)) pre)
    (last : Best (t + peak t (Outside (Remain p Y w .twin) (Inside w))) Safe tail) :
    Best t (Remain p Y w .twin) (pre ++ tail) := by
  refine ⟨DecimalExchange.join first.1 ?_ ?_,?_,?_⟩
  · rw [first.2.2]
    exact last.1
  · intro X m U n e
    exact (first.2.1 _ m).2 (TwinRows.ideal w _ _ e (TwinRows.low r.payload (last.2.1 _ n)))
  · intro X m
    rcases List.mem_append.mp m with a|b
    · exact (first.2.1 _ a).1
    exact TwinRows.allow r (last.2.1 _ b)
  rw [List.length_append,first.2.2,last.2.2,
    GlobalExchange.factor _ _ (TwinRows.ideal w) h,TwinRows.inside r]

/-- Any optimal marked block from the other row can precede the
unchanged unmarked suffix of this optimum. -/
theorem transport {p' Y' : Small.Bi} {w' : Bi}
    (r : Shift.Order p Y w) (s : Shift.Order p' Y' w') {t : Nat}
    (h : Affordable t (Remain p Y w .twin) (Inside w))
    (k : Affordable t (Remain p' Y' w' .twin) (Inside w'))
    (opt : Best t (Remain p Y w .twin) xs) :
    ∃ pre tail, xs = pre ++ tail ∧ Best t (Outside (Remain p Y w .twin) (Inside w)) pre ∧
      ∀ ys, Best t (Outside (Remain p' Y' w' .twin) (Inside w')) ys →
        Best t (Remain p' Y' w' .twin) (ys ++ tail) := by
  obtain ⟨pre,tail,eq,first,last,_⟩ := sorted r h opt
  rw [TwinRows.outside r s t] at last
  exact ⟨pre,tail,eq,first,fun _ start => join s k start last⟩

#print axioms extendsSafe
#print axioms sorted
#print axioms join
#print axioms transport
end TreeThree.TwinSorted
