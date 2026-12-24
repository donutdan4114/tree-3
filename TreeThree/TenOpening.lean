import TreeThree.GreenForests
import TreeThree.MarkedNextWide
import TreeThree.SharedFinish
import TreeThree.SimplePhaseOptimal
import TreeThree.Ninth

/-! Transport the optimal marked blocks all the way back to the
original uppercase game, with one common renaming of the colours. -/
namespace TreeThree.TenOpening
open TreeResearch GlobalExchange
open FundingShapes (Bi unary B)
open Small (E hit)
open OpeningHC (D)
open Seven (leaves)
open SixClass (double)
open Phase (Best Divided Block)
open MultiOrder (Only paint)
open Nine (choice)
open MarkedNext (Wide Double Complex Simple)
open FriedmanOrderBridge (TREE)

variable {p Y : Small.Bi} {w : Bi} {xs : List Small.Bi}

def row (p Y : Small.Bi) (w : Bi) (front : List Small.Bi) :=
  ∃ x y a b c d U T, front = [x,y,a,b,c,d,U,T] ∧
    (E x D.1 ∧ E D.1 x) ∧ (E y D.2 ∧ E D.2 y) ∧
    (E a p ∧ E p a) ∧ (E b Y ∧ E Y b) ∧
    (E c (double (unary B w)) ∧ E (double (unary B w)) c) ∧
    (E d (leaves (unary B w) 0 0) ∧ E (leaves (unary B w) 0 0) d) ∧
    U.n = 8 ∧ (E U (Eight.choice (unary B w) .bgg) ∧ E (Eight.choice (unary B w) .bgg) U) ∧
    T.n = 9 ∧ (E T (choice (unary B w) .twin) ∧ E (choice (unary B w) .twin) T)

def parts (p Y : Small.Bi) (w : Bi) (moves : List Small.Bi) :=
  ∃ a b c d, moves = (a ++ b ++ c) ++ d ∧
    Block 10 (Wide p Y w) a ∧
    Block (10 + peak 10 (Wide p Y w)) (Double p Y w) b ∧
    Block (10 + peak 10 (Complex p Y w)) (Simple p Y w) c ∧
    Best (10 + Twin.marked p Y w 10) DGoal.Safe d ∧
    Phase.Spends (10 + Twin.marked p Y w 10) d

theorem forced (h : Nine.Starts xs) :
    ∃ front tail p Y w, xs = front ++ tail ∧ Shift.Order p Y w ∧
      row p Y w front ∧ parts p Y w tail := by
  obtain ⟨x,y,a,b,c,d,U,T,tail,p,Y,w,rfl,hx,hy,r,_,ea,eb,ec,ed,sz,eu,n,et,opt⟩ := h
  obtain ⟨pre,post,rfl,top,last,spent⟩ := Twin.sorted r (Nat.le_refl 10) opt
  obtain ⟨us,vs,ws,rfl,u,v,q⟩ := MarkedNext.phases r (Nat.le_refl 10) top
  exact ⟨[x,y,a,b,c,d,U,T],_,p,Y,w,rfl,r,
    ⟨x,y,a,b,c,d,U,T,rfl,hx,hy,ea,eb,ec,ed,sz,eu,n,et⟩,
    us,vs,ws,post,rfl,u,v,q,last,spent⟩

theorem first (r : Shift.Order p Y w) (h : parts p Y w xs) :
    ∃ T rest, xs = T :: rest ∧ T.n = 10 ∧
      ∃ n, ∃ us : Fin n → Bi, (∀ i, ¬EJ.Has (us i)) ∧ 3 ≤ n ∧
        ((List.finRange n).map fun i => (us i).nodes.length).sum = 5 ∧
        MarkedNext.SameTree (T5.frame (unary B w) us) T := by
  obtain ⟨a,b,c,d,rfl,⟨best,T,ts,rfl,size⟩,_⟩ := h
  obtain ⟨n,us,clear,le,same⟩ := MarkedNext.wideCases r (best.2.1 T (.head _))
  have len := same.size
  rw [T5.frameSize r.payload.size,size] at len
  exact ⟨T,_,rfl,size,n,us,clear,le,by omega,same⟩

theorem three {xs : List (TreeResearch.Tree 3)} (legal : TreeLegal 1 xs) (opt : xs.length = TREE 3) :
    ∃ (first : TreeResearch.Tree 3) (d : Fin 3) (ys : List Small.Bi) (a : Fin 2)
      (front tail : List Small.Bi) (last : List (TreeResearch.Tree 1)) (p Y : Small.Bi) (w : Bi),
      xs = first :: ys.map (OpeningEquivalence.includeTree d) ∧ first.n = 1 ∧ Only d first ∧
      ys.map (paint a 1) = (front ++ tail) ++ last.map (MultiOrder.mono 1) ∧
      Shift.Order p Y w ∧ row p Y w front ∧ parts p Y w tail ∧ Divided 0 (front ++ tail) last := by
  obtain ⟨first,d,ys,a,pre,last,eq,size,pure,v,start,div⟩ := Nine.three legal opt
  obtain ⟨front,tail,p,Y,w,rfl,r,b,c⟩ := forced start
  exact ⟨first,d,ys,a,front,tail,last,p,Y,w,eq,size,pure,v,r,b,c,div⟩

theorem formula (r : Shift.Order p Y w) :
    TREE 3 = SharedFinish.run (SharedFinish.run (5 + (peak 10 (Wide p Y w) +
      peak (10 + peak 10 (Wide p Y w)) (Double p Y w))) + 7) - 1 := by
  rw [SharedFinish.formula r,SharedFinish.input,MarkedNext.splitWide r (Nat.le_refl 10)]

theorem doubleTie {q Z : Small.Bi} {v : Bi} (r : Shift.Order p Y w) (s : Shift.Order q Z v) :
    peak (10 + GreenForests.value 5) (Double p Y w) =
      peak (10 + GreenForests.value 5) (Double q Z v) := by
  have eq := SharedFinish.same r s
  rw [MarkedNext.splitWide r (Nat.le_refl 10),MarkedNext.splitWide s (Nat.le_refl 10),
    GreenForests.tenth r,GreenForests.tenth s] at eq
  exact Nat.add_left_cancel eq

theorem forest (r : Shift.Order p Y w) :
    TREE 3 = SharedFinish.run (SharedFinish.run (5 + (GreenForests.value 5 +
      peak (10 + GreenForests.value 5) (Double p Y w))) + 7) - 1 := by
  rw [formula r,GreenForests.tenth r]

#print axioms first
#print axioms forest
#print axioms doubleTie
#print axioms three
#print axioms formula
end TreeThree.TenOpening
