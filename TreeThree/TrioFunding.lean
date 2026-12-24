import TreeThree.TrioFinal
import TreeThree.NestedRunArithmetic

/-! The nested construction fits entirely in the first of the three
phases. The other two are available in full afterwards. -/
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
open NestedRun (tag tagSize tagGreen sides code clear)
open WidthBoost (padLength)

theorem thickRow (s : Payload w) (A : TreeResearch.Tree 1) (d : Nat) (c : ¬Has X) :
    AllThree w (real (code w (tag A) d X)) := by
  have p := clear (tagGreen A) c d
  refine ⟨QuadPhase.triple w (a:=sides (tag A) d X) p,(TrioPrune.heavy s p).mpr ?_⟩
  intro i
  rcases NestedRun.trio i with rfl|rfl|rfl
  · change 2 ≤ (WidthBoost.pad 1 ((tag A).nodes.length+d) X).nodes.length
    rw [padLength,tagSize]
    omega
  · change 2 ≤ (WidthBoost.pad 1 d (tag A)).nodes.length
    rw [padLength,tagSize]
    omega
  change 2 ≤ (tag A).nodes.length
  rw [tagSize]
  omega

theorem thickLower : NestedRun.length ≤ thick initial := by
  have s : Payload (DPrelude.green 2) := .inl rfl
  obtain ⟨ts,leg,_,sz⟩ := (peakSpec (281474976710640+1)
    (fun _ : TreeResearch.Tree 1 => True)).1
  change ts.length = NestedRun.count at sz
  have pos : 0 < ts.length := by rw [sz]; have := NestedRun.ample; omega
  have fit : 3*12 + 12 + 3*(281474976710640+1) ≤ initial+5 := by decide
  obtain ⟨us,ok,n,each⟩ := NestedRun.replay s leg pos (by decide : 12 ≤ 12) fit
  rw [sz] at n
  rw [←thickEq s]
  have h := (peakSpec (initial+5) (AllThree (DPrelude.green 2))).2 (us.map real)
    (transfer real (fun e => (NativeBranches.exact ..).mpr e) (fun _ => Nat.le_refl _) ok) (by
      intro U m
      obtain ⟨V,v,rfl⟩ := List.mem_map.mp m
      obtain ⟨A,_,d,X,c,rfl⟩ := each V v
      exact thickRow s A d c)
  rw [List.length_map] at h
  exact n.trans h

theorem optimalPlay {p Y : Small.Bi} (r : Shift.Order p Y w) :
    Band.Play (WidthBoost.Wide p Y w 3) 10 wide := by
  obtain ⟨xs,ok,len⟩ := (GreenForests.spec 5).1
  let make (F : GreenForests.Forest) := frame (unary B w) F.arms
  have legal : Spine.Run 10 (xs.map make) := by
    have h := (GreenForests.pack r ok).1
    have eq : xs.map (GreenForests.code w) = (xs.map make).map real := by
      rw [List.map_map]; rfl
    rw [eq] at h
    clear eq
    suffices ∀ (ys : List Bi) (n : Nat), TreeLegal n (ys.map real) → Spine.Run n ys from
      this _ _ h
    intro ys
    induction ys with
    | nil => exact fun _ _ => trivial
    | cons X ys ih =>
      intro n a
      exact ⟨a.1,fun U m e => a.2.1 _ (List.mem_map_of_mem m) ((NativeBranches.exact ..).mp e),
        ih _ a.2.2⟩
  refine ⟨_,legal,by rw [List.length_map,len,forest],?_⟩
  intro U m
  obtain ⟨F,_,rfl⟩ := List.mem_map.mp m
  exact ⟨(MarkedNext.wideValid r F.green F.width).1.1,F.n,F.width,F.arms,EightGreen.noTag F.green,rfl⟩

#print axioms thickLower
#print axioms optimalPlay

end TreeThree.Trio
