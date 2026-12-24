import TreeThree.ElevenLength

/-! Lift the block decomposition back to the original three-colour game. -/
namespace TreeThree.Eleven
open TreeResearch GlobalExchange
open NativeBranches FundingShapes EJ
open Small (E)
open MarkedNext (Wide SameTree)
open T5 (arms frame)
open Greens (gs)
open Phase (Best)

variable {p Y T U V : Small.Bi} {w : Bi} {xs ys : List Small.Bi} {t n : Nat}

open GoucherRuns (weak)
open QuadPhase (Free triples Link OptimalGreen)
open FriedmanOrderBridge (TREE)
open MultiOrder (Only paint)
open TenOpening (row parts)
open MarkedNext (Double)

theorem targetSize (s : Shift.Payload w) : (Target w).nodes.length = 11 := by
  rw [Target,T5.frameSize s.size]
  decide

def layout (w : Bi) (xs : List Small.Bi) :=
  ∃ (T U : Small.Bi) (quads trios rest greens : List Small.Bi),
    xs = T :: U :: ((quads ++ trios) ++ rest) ∧
    T.n = 10 ∧ SameTree (blades w 5) T ∧ U.n = 11 ∧ SameTree (Target w) U ∧
    Best 12 (Free w) quads ∧ OptimalGreen greens ∧ List.Forall₂ (Link w) quads greens ∧
    quads.length = weak 3 ∧ 844424930131960 ≤ quads.length ∧
    Best (12 + weak 3) (Triple w) trios ∧ trios.length = triples (7 + weak 3)

theorem blocks (r : Shift.Order p Y w) (h : parts p Y w xs) : layout w xs := by
  obtain ⟨a,b,c,d,rfl,⟨best,_⟩,_⟩ := h
  obtain ⟨T,U,quads,trios,rfl,ten,eleven,q,t⟩ := sequence r best
  obtain ⟨greens,g,links⟩ := QuadPhase.optimal r.payload q
  have len := q.2.2.trans (QuadPhase.twelve r.payload)
  exact ⟨T,U,quads,trios,b++c++d,greens,by simp [List.append_assoc],
    ten.size.symm.trans (NineTriple.leafSize r.payload 5),ten,
    eleven.size.symm.trans (targetSize r.payload),eleven,q,g,links,len,
    GreenStem.giroux.trans len.ge,t,t.2.2.trans (QuadPhase.shifted r.payload _)⟩

theorem optimal {moves : List (TreeResearch.Tree 3)} (legal : TreeLegal 1 moves) (opt : moves.length = TREE 3) :
    ∃ (first : TreeResearch.Tree 3) (d : Fin 3) (ys : List Small.Bi) (a : Fin 2)
      (front tail : List Small.Bi) (last : List (TreeResearch.Tree 1)) (p Y : Small.Bi) (w : Bi),
      moves = first :: ys.map (OpeningEquivalence.includeTree d) ∧ first.n = 1 ∧ Only d first ∧
      ys.map (paint a 1) = (front ++ tail) ++ last.map (MultiOrder.mono 1) ∧
      Shift.Order p Y w ∧ row p Y w front ∧ front.length = 8 ∧
      layout w tail ∧ parts p Y w tail ∧ Phase.Divided 0 (front ++ tail) last := by
  obtain ⟨first,d,ys,a,front,T,rest,last,p,Y,w,eq,size,pure,v,r,b,len,_,_,c,div⟩ :=
    TenOpening.optimal legal opt
  exact ⟨first,d,ys,a,front,T::rest,last,p,Y,w,eq,size,pure,v,r,b,len,blocks r c,c,div⟩

theorem formula (r : Shift.Order p Y w) :
    TREE 3 = SharedFinish.run (SharedFinish.run (5 + (length +
      peak (10 + length) (Double p Y w))) + 7) - 1 := by
  rw [TenOpening.formula r,wideLength r]

#print axioms blocks
#print axioms optimal
#print axioms formula
end TreeThree.Eleven
