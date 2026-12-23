import TreeThree.BoostNext
import TreeThree.PhaseBounds

/-! The new guaranteed colour phase propagates through both numerical
recursions. Keep every older lower test when projecting to the final
score. The upper endpoints are those of PhaseBounds. -/
namespace TreeThree.BoostWindow
open ClockMath GoucherRuns
open BinarySplit (v)
open MultiOrder (W)
open FriedmanOrderBridge (TREE)
open Bracket (score)
open PhaseBounds (uHigh vHigh wHigh forward)

noncomputable def wLow := BoostNext.count + 1
noncomputable def vLow := max MarkerBound.floor (max (ternary wLow) (wLow + weak (wLow-4)))
noncomputable def uLow :=
  max (max PhaseBounds.uLow (Window.floorAt BoostNext.count)) (binary vLow)

theorem stronger : SafeBoost.count + weak SafeBoost.count < BoostNext.count := by
  obtain ⟨a,b,c,_⟩ := BoostNext.growth
  exact (a.trans_le b).trans c

theorem early : 8 ≤ BoostNext.count :=
  PhaseBounds.early.trans ((Nat.le_add_right _ _).trans stronger.le)

theorem floorW : wLow ≤ W 0 := BoostNext.colour.trans (MultiOrder.funded 0)

theorem floorV : vLow ≤ v 0 := by
  have b : weak (wLow-4) ≤ weak (W 0-4) :=
    FundingTail.peakMono _ (Nat.add_le_add_right (Nat.sub_le_sub_right floorW _) _)
  apply Nat.max_le.mpr
  refine ⟨MarkerBound.highFloor 0,?_⟩
  exact Nat.max_le.mpr ⟨(ternaryMono floorW).trans (forward 0).1,
    (Nat.add_le_add floorW b).trans (Ternary.bound 0)⟩

theorem floorU : uLow ≤ TREEn.u 0 :=
  Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨PhaseBounds.floorU,(Window.fit early BoostNext.colour).1⟩,
    (binaryMono floorV).trans (forward 0).2⟩

theorem windows :
    (wLow ≤ W 0 ∧ W 0 ≤ wHigh) ∧ (vLow ≤ v 0 ∧ v 0 ≤ vHigh) ∧
    (uLow ≤ TREEn.u 0 ∧ TREEn.u 0 ≤ uHigh) :=
  ⟨⟨floorW,PhaseBounds.windows.1.2⟩,⟨floorV,PhaseBounds.windows.2.1.2⟩,
    floorU,PhaseBounds.windows.2.2.2⟩

private theorem extra {d x y : Nat} {g : Nat → Nat} (mon : Monotone g)
    (big : ∀ z, 2*z ≤ g z) (pos : 1 ≤ x) (room : x+(d+1) ≤ y) :
    nest d g x + (d+2) ≤ nest d g y := by
  have h := nestMono (d:=d) mon big (show x ≤ y-(d+1) by omega)
  have l := (nestLarge (d:=d) big x).1
  have up := big (nest d g (y-(d+1)))
  conv => rhs; rw [nest,if_pos (show d+1<y by omega)]
  omega

theorem gainW : PhaseBounds.wLow+4 ≤ wLow := by
  have h := stronger
  have a := PhaseBounds.early
  have b := weakGrow SafeBoost.count
  unfold PhaseBounds.wLow wLow
  omega

theorem gainV : PhaseBounds.vLow+4 ≤ vLow := by
  have a := gainW
  have pos : 1 ≤ PhaseBounds.wLow := Nat.succ_pos _
  have b : weak (PhaseBounds.wLow-4) ≤ weak (wLow-4) :=
    FundingTail.peakMono _ (Nat.add_le_add_right (Nat.sub_le_sub_right (by omega) _) _)
  have c : ternary PhaseBounds.wLow + 4 ≤ ternary wLow :=
    extra (d:=2) (closeMono.comp binaryMono) pairLarge pos (by omega)
  unfold PhaseBounds.vLow vLow
  omega

theorem recursiveGain : binary PhaseBounds.vLow+5 ≤ binary vLow := by
  have a : 1 ≤ PhaseBounds.vLow :=
    (show 1 ≤ PhaseBounds.wLow from Nat.succ_pos _).trans
      ((ternaryLarge _).1.trans (Nat.le_max_left _ _))
  exact extra (d:=3) closeMono closeLarge a gainV

theorem retain : PhaseBounds.uLow ≤ uLow :=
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
    (ternaryLarge _).1.trans ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
  omega

theorem previousAtV : max FanWindow.low (Window.floorAt SafeBoost.count) ≤ vLow := by
  have s : SafeBoost.count+weak SafeBoost.count < wLow := stronger.trans_le (Nat.le_succ _)
  have t := SafeBoost.comparison.1.trans s
  have u := SafeBound.comparison.1.trans t
  have f := HighFan.comparison.1.trans u
  have g := FanGuard.comparison.1.trans f
  have a := Guard.comparison.1.trans g
  have b := AfterBand.comparison.1.trans a
  have tb : 8 ≤ BandTail.count := by
    have i := BandTail.extra
    have j := weakGrow Band.count
    have k : 7 ≤ Band.count := by unfold Band.count; omega
    omega
  have ta := Bracket.enough.trans Window.largeCount.le
  have tb' := tests tb b
  have root : Bracket.low ≤ vLow :=
    Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_max_left _ _,tb'.1⟩,tb'.2⟩
  have floor {x} (lo : 8 ≤ x) (le : x+weak x < wLow) : Window.floorAt x ≤ vLow := by
    have h := tests lo le
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨root,h.1⟩,h.2⟩
  exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨floor ta a,
    floor GuardWindow.large g⟩,floor FanWindow.large f⟩,floor PhaseBounds.early s⟩

theorem strictU : PhaseBounds.uLow < uLow := by
  have big := gainV
  have h : 1 ≤ PhaseBounds.vLow :=
    (show 1 ≤ PhaseBounds.wLow from Nat.succ_pos _).trans
      ((ternaryLarge _).1.trans (Nat.le_max_left _ _))
  have jump := (binaryLarge vLow).2 (by omega)
  have b : binary PhaseBounds.vLow < binary vLow :=
    lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0<5)) recursiveGain
  have step : PhaseBounds.uLow < binary vLow :=
    max_lt (previousAtV.trans_lt jump) b
  exact step.trans_le (Nat.le_max_right _ _)

theorem strictScore : score PhaseBounds.uLow < score uLow := by
  have a : 3 ≤ PhaseBounds.wLow := by
    have := PhaseBounds.early
    unfold PhaseBounds.wLow
    omega
  have b : PhaseBounds.wLow ≤ PhaseBounds.vLow :=
    (ternaryLarge _).1.trans (Nat.le_max_left _ _)
  exact Bracket.strict (a.trans (b.trans ((binaryLarge _).1.trans (Nat.le_max_right _ _)))) strictU

theorem bounds :
    SafeBoost.count + weak SafeBoost.count < BoostNext.count + weak BoostNext.count ∧
    BoostNext.count + weak BoostNext.count ≤ score uLow ∧
    score PhaseBounds.uLow ≤ score uLow ∧ score uLow ≤ TREE 3 ∧
    TREE 3 ≤ score uHigh ∧ score uHigh ≤ PayloadBound.limit := by
  have h := (Window.sandwich early BoostNext.colour).2.1
  have lo : Window.floorAt BoostNext.count ≤ uLow :=
    (Nat.le_max_right _ _).trans (Nat.le_max_left _ _)
  refine ⟨BoostNext.comparison.1,h.trans (Bracket.mono lo),Bracket.mono retain,?_,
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
end TreeThree.BoostWindow
