import TreeThree.TrioBlocks
import TreeThree.TrioNatural

/-! For every total starting allowance at least twenty, triples reduce
to two games without singleton variables and the weak tree function. -/
namespace TreeThree.Trio
open TreeResearch GlobalExchange NativeBranches FundingShapes EJ
open T5 (frame arms high)
open EightCover (two)
open MixedOrder (Fits frameEnter frameMatch)
open Eleven (Triple)
open QuadPhase (Plain root rootSize total matchRoot upGreen highGreen highSize)
open Shift (Payload)
open Small (E)
open MarkedNext (SameTree)
open Phase (Best)

variable {w A D X Y Z : Bi} {T U V : Small.Bi} {a b : Fin 3 → Bi}
  {t k j n : Nat} {xs : List Small.Bi}

open GoucherRuns (weak)
open QuadPhase (triples)
open TrioPrune (full half)

/-- The budget when only one branch can still vary, including both leaves. -/
noncomputable def next (t : Nat) := t + thick t + middle (t+thick t)

theorem stages (s : Payload w) (large : 20 ≤ t) (opt : Best (t+5) (Triple w) xs) :
    ∃ us vs zs, xs = us ++ vs ++ zs ∧
      Span (t+5) (AllThree w) (full w) us ∧ us.length = thick t ∧
      Span (t+thick t+5) (Both w) (half w) vs ∧ vs.length = middle (t+thick t) ∧
      Span (next t+5) (Single w) (root w (last (leaf C))) zs ∧
      zs.length = weak (next t-3) := by
  obtain ⟨us,vs,zs,eq,u,v,z,n⟩ := blocks s (by omega) opt
  have f := u.1.2.2.trans (thickEq s t)
  rw [f,Nat.add_right_comm t 5] at v
  have g := v.1.2.2.trans (middleEq s (t+thick t))
  rw [f,g,show t+5+thick t+middle (t+thick t) = next t + 5 by unfold next; omega] at z n
  rw [show next t + 5 - 8 = next t - 3 by omega] at n
  exact ⟨us,vs,zs,eq,u,f,v,g,z,n⟩

theorem length (large : 20 ≤ t) :
    triples t = thick t + middle (t+thick t) + weak (next t-3) := by
  have s : Payload (DPrelude.green 2) := .inl rfl
  obtain ⟨ys,h,p,k⟩ := (peakSpec (t+5) (Triple (DPrelude.green 2))).1
  obtain ⟨us,vs,zs,rfl,_,u,_,v,_,z⟩ := stages s large (xs:=ys) ⟨h,p,k⟩
  rw [←QuadPhase.lengthTriple s,←k,List.length_append,List.length_append,u,v,z]

def initial : Nat := 844424930131967
noncomputable def duration := thick initial + middle (initial+thick initial) + weak (next initial-3)
noncomputable def wide := 844424930131962 + duration

theorem forest : GreenForests.value 5 = wide := by
  exact WeakBlock.forest.trans (congrArg (844424930131962 + ·) (length (t:=initial) (by decide)))

open FriedmanOrderBridge (TREE)
theorem formula {p Y : Small.Bi} (r : Shift.Order p Y w) :
    TREE 3 = SharedFinish.run (SharedFinish.run (5 + (wide +
      peak (10 + wide) (MarkedNext.Double p Y w))) + 7) - 1 := by
  rw [TenOpening.forest r,forest]

#print axioms stages
#print axioms length
#print axioms forest
#print axioms formula

end TreeThree.Trio
