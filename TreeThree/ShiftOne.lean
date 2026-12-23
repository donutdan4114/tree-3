import TreeThree.ShiftReplay
import TreeThree.ShiftBonus
import TreeThree.ShiftTail

/-! The maximum from either opening at allowance t is beaten by
both openings at t+1. The proof works for arbitrary interleavings
of marked and unmarked moves. -/
namespace TreeThree.ShiftOne
open NativeBranches FundingShapes EJ
open TreeResearch GlobalExchange
open T5 (arms frame)
open Small (hit E)
open Shift (Clean Mark Payload shape)
open ShiftBonus (boost)
open ShiftReplay (Moves Rules)

variable {p Y q Z : Small.Bi} {w v : Bi} {xs : List Small.Bi} {t : Nat}

theorem fee (a : Payload w) (b : Payload v) (x : Mark) :
    (boost v x).nodes.length ≤ (shape w false x).nodes.length + 1 := by
  cases x with
  | root => rw [boost,shape,T5.unarySize,a.size,b.size]
  | plain xs _ =>
    simp only [boost,Shift.unitShape,shape,Bool.false_eq_true,if_false]
    rw [T5.frameSize a.size,T5.frameSize b.size]
    have size : (leaf B).nodes.length = 1 := rfl
    simp only [List.finRange,List.map_ofFn]
    simp only [List.ofFn_succ,T5.main,Function.comp_def,T5.slot,List.sum_cons,size]
    omega
  | side xs _ X _ _ =>
    simp only [boost,Shift.unitShape,shape]
    rw [T5.frameSize a.size,T5.frameSize b.size]
    simp only [List.finRange,List.map_ofFn]
    simp only [List.ofFn_succ,T5.main,Function.comp_def,T5.slot,List.sum_cons,T5.unarySize]
    omega
  | twin xs _ =>
    simp only [boost,Shift.unitShape,shape]
    rw [T5.frameSize a.size,T5.frameSize b.size]
    simp only [List.finRange,List.map_ofFn]
    simp only [List.ofFn_succ,T5.main,Function.comp_def,T5.slot,List.sum_cons,a.size,b.size]
    omega

theorem valid (s : Shift.Order q Z v) (x : Mark) : Moves q Z v (real (boost v x)) := by
  cases x with
  | plain | side | twin => exact ShiftGood.unitValid s _
  | root =>
    let u := Mark.plain (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    have h := ShiftGood.unitValid s u
    have e : E (real (boost v .root)) (real (Shift.unitShape v u)) :=
      (NativeBranches.exact ..).mp (ShiftBonus.contains v u)
    have no {X : Small.Bi} (a : ¬ E X (real (Shift.unitShape v u))) : ¬ E X (real (boost v .root)) :=
      fun k => a (ProfileTrees.law.trans k e)
    have m : hit (real (boost v .root)) := by
      obtain ⟨f⟩ := (NativeBranches.exact ..).mp (into (hasRoot _) (ShiftBonus.tag v .root))
      intro pure
      have bad : (0 : Fin 2) = 1 := (f.label (0 : Fin 1)).symm.trans (pure _)
      contradiction
    obtain ⟨⟨⟨⟨⟨_,first,second⟩,four⟩,five⟩,six⟩,seven⟩ := h
    exact ⟨⟨⟨⟨⟨m,no first,no second⟩,no four⟩,no five⟩,no six⟩,no seven⟩

theorem rules (a : Payload w) (s : Shift.Order q Z v) :
    Rules w v q Z 1 (boost v) (unary C) (Enters (unary C (leaf B))) where
  mark := ShiftBonus.tag _
  avoid := fun c => (ShiftGood.unitClean c).avoid s.payload
  order := ShiftBonus.reflect a s.payload
  cross := fun b c => ShiftBonus.cross a s.payload b c
  cancel := GreensOrder.cancelUnary
  valid := fun x => ⟨valid s x,ShiftBonus.green v x⟩
  clean := fun {A} c b => ⟨ShiftGood.unitLow s c b,SevenArms.rise (xs:=fun _ : Fin 1 => A) (i:=0) b⟩
  cost := fee a s.payload
  price := fun A => (T5.unarySize A).le

/-- Replay any given sequence at one extra vertex per budget, then
append four moves. No maximality assumption on the original sequence. -/
theorem extend (r : Shift.Order p Y w) (s : Shift.Order q Z v) (large : 3 ≤ t)
    (ok : TreeLegal t xs) (all : ∀ T ∈ xs, Moves p Y w T) :
    ∃ ys, TreeLegal (t+1) ys ∧ ys.length = xs.length+4 ∧ ∀ U ∈ ys, Moves q Z v U := by
  obtain ⟨ys,leg,len,each⟩ := ShiftReplay.replay r (rules r.payload s) ok all
  obtain ⟨zs,post,sz,m⟩ := ShiftTail.tail (t:=t+1+ys.length) s (by omega)
  have joined := DecimalExchange.join leg post (by
    intro U a T b e
    obtain ⟨_,V,rfl,green,_⟩ := each U a
    exact (m T b).2 (ProfileTrees.law.trans ((NativeBranches.exact ..).mp green) e))
  refine ⟨ys++zs,joined,by rw [List.length_append,len,sz],?_⟩
  intro U u
  exact (List.mem_append.mp u).elim (fun k => (each U k).1) (fun k => (m U k).1)

/-- In particular, the better of the two actual colour continuations
loses by at least four to either of the relaxed continuations. -/
theorem step (r : Shift.Order p Y w) (s : Shift.Order q Z v) (large : 3 ≤ t) :
    peak t (Moves p Y w) + 4 ≤ peak (t+1) (Moves q Z v) := by
  obtain ⟨xs,h,k,l⟩ := (peakSpec t (Moves p Y w)).1
  obtain ⟨ys,g,n,m⟩ := extend r s large h k
  have le := (peakSpec (t+1) (Moves q Z v)).2 ys g m
  rwa [n,l] at le

#print axioms rules
#print axioms extend
#print axioms step
end TreeThree.ShiftOne
