import TreeThree.MarkedNextMiddle

/-! Every optimal marked play has three successive optimal phases.
The first consists of all-green forests with at least three sides.
Pairs come next and the remaining simple moves come last. -/
namespace TreeThree.MarkedNext
open TreeResearch NativeBranches FundingShapes EJ
open GlobalExchange (Outside Inside peak peakSpec Affordable)
open Small (E)
open Shift (Payload Clean)
open T5 (arms frame pair)
open MixedOrder (Fits frameEnter frameMatch main)

variable {p Y T U : Small.Bi} {w z X A D : Bi} {t n m : Nat}
  {xs : Fin n → Bi} {ys : Fin m → Bi}

open NineMix (blueMatch blueEnter)
variable {F V W Z : Bi}


open Phase (Best Spends Extends Block)

theorem wideCases (r : Shift.Order p Y w) (h : Wide p Y w T) :
    ∃ n, ∃ us : Fin n → Bi, (∀ i, ¬Has (us i)) ∧ 3 ≤ n ∧
      SameTree (frame (unary B w) us) T := by
  have hit : E (real (three w)) T := Classical.byContradiction h.2
  rcases complexCases r h.1 with ⟨n,us,d,_,eq⟩|⟨X,V,_,c,d,eq⟩
  · have sub := (NativeBranches.exact ..).mpr (ProfileTrees.law.trans hit eq.2)
    exact ⟨n,us,d,(frameMatch r.payload.size (EightGreen.noTag d) sub).le,eq⟩
  exact ((duoValid r c d).2 (ProfileTrees.law.trans hit eq.2)).elim

theorem extendDouble (r : Shift.Order p Y w) : Extends (Double p Y w) := by
  intro T h
  obtain ⟨A,V,c,d,eq⟩ := duoCases r h
  refine ⟨_,duoValid r (ShiftGood.unitClean c) d,?_,ProfileTrees.law.trans eq.2
    ((NativeBranches.exact ..).mp (duoEnter w (SevenArms.up _) (EChain.self _)))⟩
  change (duo w (unary C A) V).nodes.length = _
  rw [←eq.size,duoSize r.payload,duoSize r.payload,T5.unarySize]
  omega

theorem extendWide (r : Shift.Order p Y w) : Extends (Wide p Y w) := by
  intro T h
  obtain ⟨n,us,clear,le,eq⟩ := wideCases r h
  have sub : Fits us us := ⟨id,Function.injective_id,fun _ => EChain.self _⟩
  refine ⟨_,wideValid r (EightGreen.greenArms clear) (by omega),?_,ProfileTrees.law.trans eq.2
    ((NativeBranches.exact ..).mp (frameEnter (ShiftOrder.skip sub _) _))⟩
  change (frame (unary B w) (arms (leaf C) us)).nodes.length = _
  rw [←eq.size,T5.frameSize r.payload.size,T5.frameSize r.payload.size]
  simp only [List.finRange,List.map_ofFn]
  simp only [List.ofFn_succ,Function.comp_def,T5.main,T5.slot,
    List.sum_cons,show (leaf C).nodes.length = 1 from rfl]
  omega

theorem splitWide (r : Shift.Order p Y w) (h : 10 ≤ t) :
    peak t (Complex p Y w) = peak t (Wide p Y w) +
      peak (t + peak t (Wide p Y w)) (Double p Y w) :=
  GlobalExchange.factor _ _ (narrowIdeal w) (widthAffordable r h)

theorem sortedWide (r : Shift.Order p Y w) (h : 10 ≤ t)
    {moves : List Small.Bi} (opt : Best t (Complex p Y w) moves) :
    ∃ pre tail, moves = pre ++ tail ∧ Block t (Wide p Y w) pre ∧
      Block (t + peak t (Wide p Y w)) (Double p Y w) tail := by
  obtain ⟨pre,tail,eq,a,b,_⟩ := Phase.separate (narrowIdeal w) (widthAffordable r h)
    (extendDouble r) opt
  have wide : Wide p Y w (real (three w)) := wideValid r (fun _ => Eight.green) (by decide)
  have few := duoValid r Eight.cleanB Eight.green
  refine ⟨pre,tail,eq,Phase.block (extendWide r) a wide (by rw [threeSize r.payload]; omega),
    Phase.block (extendDouble r) b few ?_⟩
  change (duo w (leaf B) (leaf C)).nodes.length ≤ _
  rw [duoSize r.payload,show (leaf C).nodes.length=1 from rfl,show (leaf B).nodes.length=1 from rfl]
  omega

theorem phases (r : Shift.Order p Y w) (h : 10 ≤ t)
    {moves : List Small.Bi} (opt : Best t (Game p Y w) moves) :
    ∃ wide pairs single, moves = wide ++ pairs ++ single ∧ Block t (Wide p Y w) wide ∧
      Block (t + peak t (Wide p Y w)) (Double p Y w) pairs ∧
      Block (t + peak t (Complex p Y w)) (Simple p Y w) single := by
  obtain ⟨pre,tail,eq,a,b,_⟩ := sorted r h opt
  obtain ⟨wide,pairs,u,c,d⟩ := sortedWide r h a
  refine ⟨wide,pairs,tail,by rw [eq,u],c,d,Phase.block (extend r) b (root r) ?_⟩
  exact r.payload.size.le.trans (by omega)

theorem fullWide (r : Shift.Order p Y w) (h : 10 ≤ t)
    {moves : List Small.Bi} (opt : Best t (Game p Y w) moves) :
    ∃ T rest, moves = T :: rest ∧ T.n = t ∧ Wide p Y w T := by
  obtain ⟨wide,pairs,tail,eq,⟨best,T,us,rfl,size⟩,_⟩ := phases r h opt
  exact ⟨T,_,eq,size,best.2.1 _ (.head _)⟩

theorem tenth (r : Shift.Order p Y w)
    {moves : List Small.Bi} (opt : Best 10 (Game p Y w) moves) :
    ∃ T rest, moves = T :: rest ∧ T.n = 10 ∧
      ∃ n, ∃ us : Fin n → Bi, (∀ i, ¬Has (us i)) ∧ 3 ≤ n ∧
        SameTree (frame (unary B w) us) T := by
  obtain ⟨T,rest,eq,size,h⟩ := fullWide r le_rfl opt
  exact ⟨T,rest,eq,size,wideCases r h⟩

#print axioms wideCases
#print axioms splitWide
#print axioms sortedWide
#print axioms phases
#print axioms fullWide
#print axioms tenth
end TreeThree.MarkedNext
