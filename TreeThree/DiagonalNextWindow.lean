import TreeThree.DiagonalNextMarker

/-! Strict phase-by-phase projections of the iterated diagonal bound. -/
namespace TreeThree.DiagonalNext
open ClockMath GoucherRuns
open BinarySplit (v)
open MultiOrder (W)
open FriedmanOrderBridge (TREE)
open Bracket (score)
open PhaseBounds (uHigh vHigh wHigh forward)

noncomputable def wLow := DiagonalNext.count + 1
noncomputable def vLow := max (ternary wLow) (wLow + weak (wLow-4))
noncomputable def uLow :=
  max (max BoostWindow.uLow (Window.floorAt DiagonalNext.count)) (binary vLow)

theorem stronger : BoostNext.count + weak BoostNext.count < DiagonalNext.count := by
  obtain ⟨a,b,c,_⟩ := DiagonalNext.growth
  exact (a.trans_le b).trans c

theorem early : 8 ≤ DiagonalNext.count :=
  BoostWindow.early.trans ((Nat.le_add_right _ _).trans stronger.le)

theorem floorW : wLow ≤ W 0 := DiagonalNext.colour.trans (MultiOrder.funded 0)

theorem floorV : vLow ≤ v 0 := by
  have b : weak (wLow-4) ≤ weak (W 0-4) :=
    FundingTail.peakMono _ (Nat.add_le_add_right (Nat.sub_le_sub_right floorW _) _)
  exact Nat.max_le.mpr ⟨(ternaryMono floorW).trans (forward 0).1,
    (Nat.add_le_add floorW b).trans (Ternary.bound 0)⟩

theorem floorU : uLow ≤ TREEn.u 0 :=
  Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨BoostWindow.floorU,(Window.fit early DiagonalNext.colour).1⟩,
    (binaryMono floorV).trans (forward 0).2⟩

theorem windows :
    (wLow ≤ W 0 ∧ W 0 ≤ wHigh) ∧ (vLow ≤ v 0 ∧ v 0 ≤ vHigh) ∧
    (uLow ≤ TREEn.u 0 ∧ TREEn.u 0 ≤ uHigh) :=
  ⟨⟨floorW,BoostWindow.windows.1.2⟩,⟨floorV,BoostWindow.windows.2.1.2⟩,
    floorU,BoostWindow.windows.2.2.2⟩

private theorem extra {d x y : Nat} {g : Nat → Nat} (mon : Monotone g)
    (big : ∀ z, 2*z ≤ g z) (pos : 1 ≤ x) (room : x+(d+1) ≤ y) :
    nest d g x + (d+2) ≤ nest d g y := by
  have h := nestMono (d:=d) mon big (show x ≤ y-(d+1) by omega)
  have l := (nestLarge (d:=d) big x).1
  have up := big (nest d g (y-(d+1)))
  conv => rhs; rw [nest,if_pos (show d+1<y by omega)]
  omega

theorem gainW : BoostWindow.wLow+4 ≤ wLow := by
  have h := stronger
  have a := BoostWindow.early
  have b := weakGrow BoostNext.count
  unfold BoostWindow.wLow wLow
  omega

private theorem gainAux {x y m : Nat} (pos : 1 ≤ x) (a : x+4 ≤ y) (d : m < y) (lo : 8 ≤ y) :
    max m (max (ternary x) (x+weak (x-4))) + 4 ≤ max (ternary y) (y+weak (y-4)) := by
  have b : weak (x-4) ≤ weak (y-4) :=
    FundingTail.peakMono _ (Nat.add_le_add_right (Nat.sub_le_sub_right (by omega) _) _)
  have c : ternary x + 4 ≤ ternary y :=
    extra (d:=2) (closeMono.comp binaryMono) pairLarge pos (by omega)
  have := weakGrow (y-4)
  omega

private theorem money : MarkerBound.floor < wLow :=
  oldFloor.trans_lt (stronger.trans_le (Nat.le_succ _))

private theorem gainAux2 : max MarkerBound.floor
    (max (ternary BoostWindow.wLow) (BoostWindow.wLow+weak (BoostWindow.wLow-4)))+4 ≤
    max (ternary wLow) (wLow+weak (wLow-4)) :=
  gainAux (Nat.succ_pos _) gainW money (early.trans (Nat.le_succ _))

private theorem prev : BoostWindow.vLow ≤ vLow-4 := by
  have h := gainAux2
  unfold vLow
  exact Nat.max_le.mpr ⟨by omega,by omega⟩

theorem gainV : BoostWindow.vLow+4 ≤ vLow := by
  have h := prev
  have e : 4 ≤ vLow :=
    (show 4 ≤ wLow by have := early; unfold wLow; omega).trans
      ((ternaryLarge _).1.trans (Nat.le_max_left _ _))
  omega

private theorem recAux {x y : Nat} (a : 1 ≤ x) (b : x+4 ≤ y) : binary x+5 ≤ binary y :=
  extra (d:=3) closeMono closeLarge a b

theorem recursiveGain : binary BoostWindow.vLow+5 ≤ binary vLow := by
  have a : 1 ≤ BoostWindow.vLow :=
    (show 1 ≤ BoostWindow.wLow from Nat.succ_pos _).trans
      ((ternaryLarge _).1.trans ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _)))
  exact recAux a gainV

theorem retain : BoostWindow.uLow ≤ uLow :=
  (Nat.le_max_left _ _).trans (Nat.le_max_left _ _)

private theorem arithmetic {x : Nat} (hx : 8 ≤ x) :
    Bootstrap.noncomb (x-2) (x+1) ≤ x + weak x + 1 := by
  let d := Amplify.depth (x-2)
  have fit : 4+12*d+d ≤ x+1 := by unfold d Amplify.depth; omega
  have cap := (GlobalExchange.peakSpec (x+1) (fun _ : TreeResearch.Tree 1 => True)).2
  have a : Cascade.finish (Amplify.depth (x+1-3)) (x+1) ≤ x + weak x + 1 := by
    obtain ⟨xs,h,_,len⟩ := Cascade.native (Amplify.depth (x+1-3)) (x+1)
      (by unfold Amplify.depth; omega)
    have b := cap _ h (fun _ _ => trivial)
    rw [List.length_map] at b
    unfold weak
    omega
  have b : x+1 + Amplify.length d d ≤ x + weak x + 1 := by
    obtain ⟨xs,h,_,len⟩ := Amplify.construct d d
    have good : TreeResearch.TreeLegal (x+1) (xs.map Amplify.output) :=
      TreeResearch.transfer Amplify.output (fun e => (NativeBranches.exact ..).mpr e)
        (fun _ => Nat.le_refl _) (TreeResearch.relax h fit)
    have r := cap _ good (fun _ _ => trivial)
    rw [List.length_map,len] at r
    unfold weak
    omega
  exact Nat.max_le.mpr ⟨a,b⟩

private theorem tests {x : Nat} (hx : 8 ≤ x) (le : x+weak x < wLow) :
    Bootstrap.noncomb (x-2) (x+1) ≤ vLow ∧ Bracket.last (x+weak x-1)+1 ≤ vLow := by
  have p := (Bracket.inverse (show 7 ≤ x+weak x-1 by omega)
    (Bracket.last (x+weak x-1))).mpr (Nat.le_refl _)
  have q := Bracket.grows (Bracket.last (x+weak x-1))
  have r := arithmetic hx
  have base : wLow ≤ vLow :=
    (ternaryLarge _).1.trans (Nat.le_max_left _ _)
  omega

theorem previousAtV : Window.floorAt BoostNext.count ≤ vLow := by
  have s : BoostNext.count+weak BoostNext.count < wLow := stronger.trans_le (Nat.le_succ _)
  have a := tests BoostWindow.early s
  have b := BoostWindow.previousAtV
  have c := gainV
  have e : max FanWindow.low (Window.floorAt SafeBoost.count) ≤ vLow := by omega
  have root : Bracket.low ≤ vLow := (Nat.le_max_left _ _).trans
    ((Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans e))
  exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨root,a.1⟩,a.2⟩

theorem strictU : BoostWindow.uLow < uLow := by
  have big := gainV
  have h : 1 ≤ BoostWindow.vLow :=
    (show 1 ≤ BoostWindow.wLow from Nat.succ_pos _).trans
      ((ternaryLarge _).1.trans ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _)))
  have jump := (binaryLarge vLow).2 (by omega)
  have b : binary BoostWindow.vLow < binary vLow :=
    lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0<5)) recursiveGain
  have small := BoostWindow.strictU
  have step : BoostWindow.uLow < binary vLow := by
    have h := previousAtV.trans_lt jump
    unfold BoostWindow.uLow at *
    omega
  exact step.trans_le (Nat.le_max_right _ _)

theorem strictScore : score BoostWindow.uLow < score uLow := by
  have a : 3 ≤ BoostWindow.wLow := by
    have := BoostWindow.early
    unfold BoostWindow.wLow
    omega
  have b : BoostWindow.wLow ≤ BoostWindow.vLow :=
    (ternaryLarge _).1.trans ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
  exact Bracket.strict (a.trans (b.trans ((binaryLarge _).1.trans (Nat.le_max_right _ _)))) strictU

theorem bounds :
    BoostNext.count + weak BoostNext.count < DiagonalNext.count + weak DiagonalNext.count ∧
    DiagonalNext.count + weak DiagonalNext.count ≤ score uLow ∧
    score BoostWindow.uLow ≤ score uLow ∧ score uLow ≤ TREE 3 ∧
    TREE 3 ≤ score uHigh ∧ score uHigh ≤ PayloadBound.limit := by
  have h := (Window.sandwich early DiagonalNext.colour).2.1
  have lo : Window.floorAt DiagonalNext.count ≤ uLow :=
    (Nat.le_max_right _ _).trans (Nat.le_max_left _ _)
  refine ⟨DiagonalNext.comparison.1,h.trans (Bracket.mono lo),Bracket.mono retain,?_,
    PhaseBounds.bounds.2.2.2⟩
  rw [Bracket.formula]
  exact Bracket.mono floorU

#print axioms previousAtV
#print axioms strictU
#print axioms strictScore
#print axioms windows
#print axioms gainW
#print axioms gainV
#print axioms recursiveGain
#print axioms retain
#print axioms bounds
end TreeThree.DiagonalNext
