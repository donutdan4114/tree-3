import TreeThree.ElevenSingle
import TreeThree.WidthBoostPlay

import TreeThree.GreenStem

/-! A long reserve of green quadruples from a one-colour game. -/
namespace TreeThree.Eleven
open TreeResearch GlobalExchange
open GoucherRuns (weak)
open NativeBranches FundingShapes EJ
open Small (E)
open MarkedNext (Wide SameTree)
open T5 (arms frame)
open Greens (gs)
open MixedOrder (Fits frameEnter frameMatch)
open Phase (Best)

variable {p Y T U V : Small.Bi} {w X : Bi} {xs ys : List Small.Bi} {t n : Nat}

def blades (w : Bi) (n : Nat) := frame (unary B w) (gs n)

theorem fitsLeaves {us : Fin n → Bi} (clear : ∀ i, ¬Has (us i)) {k : Nat} (le : k ≤ n) :
    Fits (gs k) us :=
  ⟨Fin.castLE le,fun _ _ e => Fin.ext (congrArg (Fin.val (n:=n)) e),
    fun _ => DModel.green (clear _)⟩

theorem noSmall (s : Shift.Payload w) (h : Triple w T) :
    ¬ E (real (blades w 4)) T := by
  obtain ⟨us,c,eq⟩ := h
  intro e
  have le : 4 ≤ 3 := (frameMatch (xs:=gs 4) s.size (EightGreen.noTag c)
    ((NativeBranches.exact ..).mpr (ProfileTrees.law.trans e eq.2))).le
  contradiction

theorem four (q : Quad w T) : E (real (blades w 4)) T := by
  obtain ⟨us,c,eq⟩ := q
  exact ProfileTrees.law.trans
    ((NativeBranches.exact ..).mp (frameEnter (fitsLeaves c le_rfl) _)) eq.1

theorem retainWide (r : Shift.Order p Y w) (g : MarkedNext.Game p Y w T)
    (lo : E (real (blades w 3)) U) (hi : E U T) : Wide p Y w U := by
  have h : Enters (MarkedNext.test w C) (blades w 3) := by
    apply frameEnter
    refine ⟨Fin.castSucc,Fin.castSucc_injective _,?_⟩
    intro i
    rcases EJPrelude.twoCases i with rfl|rfl <;> exact EChain.self _
  exact ⟨MarkedNext.retain r g (ProfileTrees.law.trans ((NativeBranches.exact ..).mp h) lo) hi,
    fun miss => miss lo⟩

theorem warmShape (r : Shift.Order p Y w) (h : WidthBoost.Wide p Y w 4 X) :
    Wide p Y w (real X) ∧ E (real (blades w 4)) (real X) := by
  obtain ⟨g,k,le,us,_,rfl⟩ := h
  have arity {m} {vs : Fin m → Bi} (c : ∀ i, Shift.Clean (vs i))
      (e : E (real (frame (unary B w) us)) (real (frame (unary B w) vs))) : 4 ≤ m :=
    le.trans (frameMatch r.payload.size (fun i => (c i).avoid r.payload)
      ((NativeBranches.exact ..).mpr e)).le
  have valid : Wide p Y w (real (frame (unary B w) us)) := by
    rcases MarkedNext.classify r g with v|⟨m,vs,c,d,e⟩
    · exact (MixedOrder.larger r.payload.size _ ((NativeBranches.exact ..).mpr v.2)).elim
    have bound := arity c e.2
    have match3 : Fits (gs 3) vs := by
      let f : Fin 3 → Fin m := fun i => ⟨i.val+1,by omega⟩
      refine ⟨f,fun i j eq => Fin.ext (Nat.add_right_cancel
        (congrArg (Fin.val (n:=m)) eq)),fun i => DModel.green (d _ ?_)⟩
      unfold f
      simp
    have hit := ProfileTrees.law.trans ((NativeBranches.exact ..).mp
      (frameEnter match3 (unary B w))) e.1
    exact retainWide r g hit ((NativeBranches.exact ..).mp (EChain.self _))
  obtain ⟨m,vs,c,_,eq⟩ := MarkedNext.wideCases r valid
  have bound := arity (fun i => Eight.Multi.greenClean (c i)) eq.2
  exact ⟨valid,ProfileTrees.law.trans ((NativeBranches.exact ..).mp
    (frameEnter (fitsLeaves c bound) _)) eq.1⟩

theorem warm (r : Shift.Order p Y w) :
    ∃ pre, TreeLegal 10 pre ∧ 2 + weak 3 ≤ pre.length ∧
      ∀ T ∈ pre, Wide p Y w T ∧ E (real (blades w 4)) T := by
  obtain ⟨xs,ok,len,good⟩ := WidthBoost.wideFour r
  refine ⟨xs.map real,transfer real (fun e => (NativeBranches.exact ..).mpr e)
    (fun _ => Nat.le_refl _) ok,?_,?_⟩
  · rw [List.length_map]
    exact len
  intro T m
  obtain ⟨U,h,rfl⟩ := List.mem_map.mp m
  exact warmShape r (good U h)

#print axioms warm
end TreeThree.Eleven
