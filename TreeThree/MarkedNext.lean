import TreeThree.MarkedNextExchange

/-! In every optimal marked history, all frames with at least two
arms beside the tag come first. All simpler moves form a separately
optimal suffix and its first turn is spent in full. -/
namespace TreeThree.MarkedNext
open TreeResearch NativeBranches FundingShapes EJ
open GlobalExchange (Outside Inside peak peakSpec Affordable)
open Small (E)
open Shift (Payload Clean)
open T5 (arms frame pair)
open MixedOrder (Fits frameEnter frameMatch main)

variable {p Y T U : Small.Bi} {w z X A D : Bi} {t n m : Nat}
  {xs : Fin n → Bi} {ys : Fin m → Bi}

open Phase (Best Spends Extends)

theorem SameTree.size (h : SameTree X T) : X.nodes.length = T.n :=
  Nat.le_antisymm (ProfileTrees.mono h.1) (ProfileTrees.mono h.2)

theorem extend (r : Shift.Order p Y w) : Extends (Simple p Y w) := by
  intro T g
  rcases simpleCases r g with eq|eq|⟨A,c,eq⟩
  · refine ⟨_,single r,(T5.unarySize _).trans (congrArg (·+1) eq.size),?_⟩
    exact ProfileTrees.law.trans eq.2 ((NativeBranches.exact ..).mp (SevenArms.up _))
  · refine ⟨_,side r Eight.cleanB,?_,ProfileTrees.law.trans eq.2
      ((NativeBranches.exact ..).mp (EightFour.pairStem _ _))⟩
    change (pair (unary B w) (leaf B)).nodes.length = _
    rw [←eq.size,T5.unarySize,EightFour.pairSize,show (leaf B).nodes.length=1 from rfl]
    omega
  refine ⟨_,side r (ShiftGood.unitClean c),?_,ProfileTrees.law.trans eq.2
    ((NativeBranches.exact ..).mp (EightFour.pairMono _ (SevenArms.up _)))⟩
  change (pair (unary B w) (unary C A)).nodes.length = _
  rw [←eq.size,EightFour.pairSize,EightFour.pairSize,T5.unarySize]
  omega

theorem split (r : Shift.Order p Y w) (h : 10 ≤ t) :
    Twin.marked p Y w t = peak t (Complex p Y w) +
      peak (t + peak t (Complex p Y w)) (Simple p Y w) :=
  GlobalExchange.factor _ _ (ideal w) (affordable r h)

theorem sorted (r : Shift.Order p Y w) (h : 10 ≤ t)
    {moves : List Small.Bi} (opt : Best t (Game p Y w) moves) :
    ∃ pre tail, moves = pre ++ tail ∧ Best t (Complex p Y w) pre ∧
      Best (t + peak t (Complex p Y w)) (Simple p Y w) tail ∧
      Spends (t + peak t (Complex p Y w)) tail :=
  Phase.separate (ideal w) (affordable r h) (extend r) opt

theorem testValid (r : Shift.Order p Y w) : Complex p Y w (real (test w C)) := by
  have clear : ∀ i, ¬ Has (EightCover.two (leaf C) (leaf C) i) := by
    intro i
    rcases EJPrelude.twoCases i with rfl|rfl <;> exact Eight.green
  exact ⟨TwinRows.valid r (.plain _ clear),
    fun h => h C ((NativeBranches.exact ..).mp (EChain.self _))⟩

theorem first (r : Shift.Order p Y w) (h : 10 ≤ t)
    {moves : List Small.Bi} (opt : Best t (Game p Y w) moves) :
    ∃ X pre tail, moves = (X::pre) ++ tail ∧ Best t (Complex p Y w) (X::pre) ∧
      Best (t + peak t (Complex p Y w)) (Simple p Y w) tail := by
  obtain ⟨pre,tail,eq,a,b,_⟩ := sorted r h opt
  have fit := (testSize r.payload C).le.trans ((by decide : 7 ≤ 10).trans h)
  obtain ⟨X,rest,rfl⟩ := Phase.starts a (testValid r) fit
  exact ⟨X,rest,tail,eq,a,b⟩

#print axioms extend
#print axioms split
#print axioms sorted
#print axioms first
end TreeThree.MarkedNext
