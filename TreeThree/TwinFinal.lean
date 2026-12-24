import TreeThree.TwinExchange
import TreeThree.TwinSorted
import TreeThree.EightLoss

/-! The fork and the path both start longest three-colour games.
From turn ten the two rows have the same marked maximum and then
the same unmarked game, even if the initial allowance is raised. -/
namespace TreeThree.Twin
open TreeResearch GlobalExchange
open Small (Bi hit)
open NineClocks (value left right best Wins chains stars)
open NineQuad (Remain)
open TwinRows (Inside)
open Phase (Best)
open FriedmanOrderBridge (TREE)
open MultiOrder (W)
open BinarySplit (v)
open OpeningLift (anyTree wide)
open DGoal (Safe F L)

variable {p Y p' Y' : Bi} {w w' : FundingShapes.Bi} {t : Nat} {xs : List Bi}

noncomputable def marked (p Y : Bi) (w : FundingShapes.Bi) (t : Nat) :=
  peak t (Outside (Remain p Y w .twin) (Inside w))

theorem split (r : Shift.Order p Y w) (h : 10 ≤ t) :
    peak t (Remain p Y w .twin) =
      marked p Y w t + peak (t + marked p Y w t) Safe := by
  rw [GlobalExchange.factor _ _ (TwinRows.ideal w) (affordable r h),TwinRows.inside r]
  rfl

theorem equal (r : Shift.Order p Y w) (s : Shift.Order p' Y' w') (h : 10 ≤ t) :
    peak t (Remain p Y w .twin) = peak t (Remain p' Y' w' .twin) := by
  rw [split r h,split s h]
  unfold marked
  rw [TwinRows.outside r s t]

theorem transport (r : Shift.Order p Y w) (s : Shift.Order p' Y' w') (h : 10 ≤ t)
    (opt : Best t (Remain p Y w .twin) xs) :
    ∃ pre tail, xs = pre ++ tail ∧ Best t (Outside (Remain p Y w .twin) (Inside w)) pre ∧
      ∀ ys, Best t (Outside (Remain p' Y' w' .twin) (Inside w')) ys →
        Best t (Remain p' Y' w' .twin) (ys ++ tail) :=
  TwinSorted.transport r s (affordable r h) (affordable s h) opt

theorem sorted (r : Shift.Order p Y w) (h : 10 ≤ t)
    (opt : Best t (Remain p Y w .twin) xs) :
    ∃ pre tail, xs = pre ++ tail ∧ Best t (Outside (Remain p Y w .twin) (Inside w)) pre ∧
      Best (t + marked p Y w t) Safe tail ∧ Phase.Spends (t + marked p Y w t) tail :=
  TwinSorted.sorted r (affordable r h) opt

theorem tie : left hit = right hit ∧ left anyTree = right anyTree := by
  have e : left hit = right hit := equal chains stars (Nat.le_refl 10)
  exact ⟨e,NineClocks.tie.mp e⟩

theorem wins (r : Shift.Order p Y w) : Wins p Y w := by
  have e : value hit p Y w = left hit := equal r chains (Nat.le_refl 10)
  unfold Wins best
  rw [e,tie.1,max_self]

theorem fourth : DFour.Wins F ∧ DFour.Wins L :=
  ⟨(NineClocks.wins chains).mp (wins chains),(NineClocks.wins stars).mp (wins stars)⟩

theorem realized (r : Shift.Order p Y w) (c : Fin 3) :
    ∃ tail, TreeLegal 1 (NineClocks.play c p Y w tail) ∧
      (NineClocks.play c p Y w tail).length = TREE 3 :=
  (NineClocks.attained r c).mp (wins r)

theorem endpoints (r : Shift.Order p Y w) :
    W 0 = 10 + value hit p Y w ∧
    v 0 = 10 + value (wide 0) p Y w ∧
    TREEn.u 0 = 10 + value (Front.allow 0) p Y w ∧
    TREEn.w 0 = 10 + value (Collapse.external 0) p Y w ∧
    TREE 3 = 9 + value anyTree p Y w := by
  obtain ⟨a,b,c,d,e⟩ := NineClocks.allIff r
  have h := wins r
  exact ⟨a.mpr h,b.mpr h,c.mpr h,d.mpr h,e.mpr h⟩

/-- An exact decomposition into three remaining games, each of
which still needs an evaluation. -/
theorem formula (r : Shift.Order p Y w) :
    TREE 3 = PureJump.total (10 + marked p Y w 10 + peak (10 + marked p Y w 10) Safe) := by
  have full := (EightFinal.allIff r EightClocks.full).2.2.2.2.mpr
    ((EightClocks.wins EightFinal.single r).mpr ((NineClocks.wins r).mp (wins r)))
  have f := EightLoss.factor r EightClocks.full
  have a : value hit p Y w = marked p Y w 10 + peak (10 + marked p Y w 10) Safe :=
    split r (Nat.le_refl 10)
  rw [full,f,NineClocks.split r,a]
  congr 1
  omega

#print axioms split
#print axioms equal
#print axioms sorted
#print axioms transport
#print axioms tie
#print axioms fourth
#print axioms realized
#print axioms endpoints
#print axioms formula
end TreeThree.Twin
