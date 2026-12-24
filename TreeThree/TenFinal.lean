import TreeThree.TenOpening
import TreeThree.Tenth

/-! Turn ten is forced in the original game. In the green forest
calculation its removal leaves just widths three and four. -/
namespace TreeThree.TenOpening
open TreeResearch GlobalExchange
open FundingShapes (Bi unary B)
open MarkedNext (SameTree Double)
open FriedmanOrderBridge (TREE)
open MultiOrder (Only paint)
open Phase (Divided)

theorem tenth {p Y : Small.Bi} {w : Bi} {xs : List Small.Bi}
    (r : Shift.Order p Y w) (h : parts p Y w xs) :
    ∃ T rest, xs = T :: rest ∧ T.n = 10 ∧
      SameTree (T5.frame (unary B w) (Greens.gs 5)) T := by
  obtain ⟨a,b,c,d,rfl,⟨best,T,ts,rfl,size⟩,_⟩ := h
  exact ⟨T,_,rfl,size,Tenth.first r best⟩

theorem optimal {xs : List (Tree 3)} (legal : TreeLegal 1 xs) (opt : xs.length = TREE 3) :
    ∃ (first : Tree 3) (d : Fin 3) (ys : List Small.Bi) (a : Fin 2)
      (front : List Small.Bi) (T : Small.Bi) (rest : List Small.Bi) (last : List (Tree 1))
      (p Y : Small.Bi) (w : Bi),
      xs = first :: ys.map (OpeningEquivalence.includeTree d) ∧ first.n = 1 ∧ Only d first ∧
      ys.map (paint a 1) = (front ++ T :: rest) ++ last.map (MultiOrder.mono 1) ∧
      Shift.Order p Y w ∧ row p Y w front ∧ front.length = 8 ∧ T.n = 10 ∧
      SameTree (T5.frame (unary B w) (Greens.gs 5)) T ∧
      parts p Y w (T::rest) ∧ Divided 0 (front ++ T :: rest) last := by
  obtain ⟨first,d,ys,a,front,tail,last,p,Y,w,eq,size,pure,v,r,b,c,div⟩ := three legal opt
  obtain ⟨T,rest,rfl,sz,same⟩ := tenth r c
  refine ⟨first,d,ys,a,front,T,rest,last,p,Y,w,eq,size,pure,v,r,b,?_,sz,same,c,div⟩
  obtain ⟨_,_,_,_,_,_,_,_,rfl,_⟩ := b
  rfl

#print axioms optimal
end TreeThree.TenOpening

namespace TreeThree.GreenForests
open TreeResearch NativeBranches FundingShapes
open FriedmanOrderBridge (TREE)
open GlobalExchange (peak)
open MarkedNext (Double)

def leaves : Forest := ⟨5,Greens.gs 5,fun _ => Eight.green,by decide⟩
def later (xs : List Forest) := Play 6 xs ∧ ∀ F ∈ xs, F.n ≤ 4
noncomputable def rest := value 5 - 1

theorem five (F : Forest) : embeds leaves F ↔ 5 ≤ F.n := by
  refine ⟨fun h => MixedOrder.Fits.le h,fun h => ?_⟩
  exact ⟨Fin.castLE h,fun _ _ e => Fin.ext (congrArg (Fin.val (n:=F.n)) e),
    fun i => DModel.green (F.green _)⟩

theorem lead {xs : List Forest} : Play 5 (leaves::xs) ↔ later xs := by
  refine ⟨fun h => ⟨h.2.2,fun F m => ?_⟩,fun h => ⟨le_rfl,?_,h.1⟩⟩
  · exact Nat.le_of_not_gt (fun e => h.2.1 _ m ((five F).mpr e))
  intro F m e
  exact Nat.not_lt_of_ge (h.2 F m) ((five F).mp e)

theorem remove {F : Forest} {xs : List Forest} (h : Optimal 5 (F::xs)) :
    embeds leaves F ∧ embeds F leaves ∧ later xs := by
  have r := NineClocks.chains
  have eq := Tenth.first r (T:=code (DPrelude.green 2) F)
    (rest:=xs.map (code (DPrelude.green 2))) (replay r h)
  have a := (compare r.payload leaves F).mp eq.1
  have b := (compare r.payload F leaves).mp eq.2
  refine ⟨a,b,h.1.2.2,?_⟩
  intro G m
  by_contra! big
  have e := (compare r.payload leaves G).mpr ((five G).mpr big)
  exact h.1.2.1 _ m ((compare r.payload F G).mp (ProfileTrees.law.trans eq.2 e))

theorem one : 1 ≤ value 5 := (spec 5).2 [leaves] (lead.mpr ⟨trivial,by simp⟩)

theorem residual : (∃ xs, later xs ∧ xs.length = rest) ∧ ∀ xs, later xs → xs.length ≤ rest := by
  obtain ⟨xs,ok,len⟩ := (spec 5).1
  constructor
  · cases xs with
    | nil => exact absurd one (by rw [←len]; decide)
    | cons F xs =>
      exact ⟨xs,(remove ⟨ok,len⟩).2.2,by rw [rest,←len,List.length_cons,Nat.add_sub_cancel]⟩
  intro ys h
  have cap := (spec 5).2 _ (lead.mpr h)
  rw [List.length_cons] at cap
  unfold rest
  omega

theorem formula {p Y : Small.Bi} {w : Bi} (r : Shift.Order p Y w) :
    TREE 3 = SharedFinish.run (SharedFinish.run (6 + rest +
      peak (11 + rest) (Double p Y w)) + 7) - 1 := by
  have eq : 10 + value 5 = 11 + rest := by have := one; unfold rest; omega
  rw [TenOpening.forest r,eq]
  rw [←Nat.add_assoc,show 5 + value 5 = 6 + rest by omega]

#print axioms residual
#print axioms formula
end TreeThree.GreenForests
