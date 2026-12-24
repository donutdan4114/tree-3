import TreeThree.PureFinal

/-! The arithmetic projection of a sufficiently large colour-game
count is already the exact one-colour continuation of that count. -/
namespace TreeThree.WidthBoost
open TreeResearch GlobalExchange GoucherRuns
open OuterAbsorption (Noncomb)
open CombLevels (Full ThreeOrMore)
open Bracket (score)
open HyperWindow (startU startV startW)
open ClockMath (binary binaryMono)
open DiagonalNext (uLow)
open PureFinal (count lower)

set_option exponentiation.threshold 1200

noncomputable def combStart (x : Nat) := x+1 + peak (x+1) Noncomb

theorem endgame {s : Nat} (big : 4096 ≤ s) :
    score s + 1 = s + peak s Full := by
  have next := VerifiedCombExchange.finalC2 s big
  change peak s Full = peak s ThreeOrMore +
    peak (s + peak s ThreeOrMore) TerminalAssembly.AtMostTwo at next
  have sz := Optimum.exactComb big
  have atLeast : 4096 ≤ Layers.endpoint s := by omega
  have eq := TerminalAssembly.terminal DynamicLex.antichainBound (by omega : 5 ≤ Layers.endpoint s)
    (VerifiedFinalExchange.finalExchange (Layers.endpoint s) atLeast)
  rw [next,← Nat.add_assoc,sz,eq]
  have := TowerResidues.grow (Layers.endpoint s - 3)
  unfold score
  omega

theorem pureClock {x : Nat} (large : 2^999 ≤ x+1) :
    score (combStart x) = x + weak x := by
  have big : 4096 ≤ x+1 := (by decide : 4096 ≤ 2^999).trans large
  have eq := endgame (big.trans (Nat.le_add_right _ (peak (x+1) Noncomb)))
  rw [weak,GlobalComb.exchange (x+1) large]
  unfold combStart
  omega

theorem recorded {x : Nat} (hx : 8 ≤ x) :
    Bootstrap.noncomb (x-2) (x+1) ≤ combStart x := by
  let d := Amplify.depth (x-2)
  have fit : 4+12*d+d ≤ x+1 := by unfold d Amplify.depth; omega
  have cap := (peakSpec (x+1) Noncomb).2
  unfold combStart
  apply Nat.max_le.mpr
  constructor
  · obtain ⟨xs,h,allow,len⟩ := Cascade.native (Amplify.depth (x+1-3)) (x+1)
      (by unfold Amplify.depth; omega)
    have b := cap _ h (by
      intro T m
      obtain ⟨u,k,rfl⟩ := List.mem_map.mp m
      exact allow _ k)
    rw [List.length_map] at b
    omega
  obtain ⟨xs,h,_,len⟩ := Amplify.construct d d
  have good : TreeLegal (x+1) (xs.map Amplify.output) :=
    TreeResearch.transfer Amplify.output (fun e => (NativeBranches.exact ..).mpr e)
      (fun _ => Nat.le_refl _) (TreeResearch.relax h fit)
  have b := cap _ good (by
    intro T m
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
    exact Amplify.outside u)
  rw [List.length_map,len] at b
  exact Nat.add_le_add_left b _

private theorem squeeze {a b c d e f : Nat} (ab : a ≤ b) (cd : c ≤ d)
    (ed : e ≤ d) (jump : f+5 ≤ max (max b (max (max a c) d)) e)
    (grow : b ≤ f) : max (max b (max (max a c) d)) e = d := by omega

theorem exactFloor {x : Nat} (fund : 2^999 ≤ x+1)
    (old : DiagonalNext.count + weak DiagonalNext.count < x) :
    startU x = combStart x := by
  have hx : 8 ≤ x := by have := DiagonalNext.early; omega
  have v : startV x ≤ Ternary.finish (x+1) := Nat.max_le.mpr
    ⟨PhaseBounds.largePhase _,Nat.add_le_add_left (Ternary.floor (s:=x+1) (by omega)) _⟩
  have b : binary (startV x) ≤ combStart x := by
    have a := (binaryMono v).trans (PhaseBounds.smallPhase _)
    rw [combStart,BinarySplit.exchange _ fund,←Nat.add_assoc]
    exact a
  have prev : Bracket.low ≤ uLow := by
    have e : Bracket.low ≤ DiagonalNext.vLow := (Nat.le_max_left _ _).trans
      ((Nat.le_max_left _ _).trans DiagonalNext.previousAtV)
    exact (e.trans (ClockMath.binaryLarge _).1).trans (Nat.le_max_right _ _)
  have e := pureClock fund
  have floor : Bracket.last (x + weak x - 1) + 1 = combStart x := by
    have big : 7 ≤ x+weak x-1 := by omega
    have hi := Bracket.inverse big (combStart x)
    have sm : 3 ≤ combStart x - 1 := by unfold combStart; omega
    have lg := Bracket.strict sm (by omega : combStart x - 1 < combStart x)
    have lo := Bracket.inverse big (combStart x - 1)
    omega
  have jump := HyperWindow.nextBudget old
  have grow := Bracket.grows uLow
  have emit := recorded hx
  unfold HyperWindow.startU Window.floorAt Window.earlyAt at jump ⊢
  rw [floor] at jump ⊢
  exact squeeze prev emit b jump grow

theorem funded : 2^999 ≤ PureFinal.count + 1 := by
  have h : 2^999 ≤ SafeBound.base := PureBudget.reserve
  have le := BoostNext.gainSteps (Hyper.fast SafeBound.large SafeBound.base Hyper.gainFast).1
    SafeBound.large PureFinal.rounds
  unfold PureFinal.count PureBudget.run
  omega

theorem equality : PureFinal.lower = PureFinal.count + GoucherRuns.weak PureFinal.count := by
  rw [lower,exactFloor funded PureFinal.large,pureClock funded]

#print axioms equality
end TreeThree.WidthBoost
