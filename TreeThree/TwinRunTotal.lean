import TreeThree.TwinRun
import TreeThree.Repeated

/-! Spend the longer width-three play on repeated pairs of width-two
plays and a final whole-game jump. This comparison starts at the full
preceding lower bound, including its final one-colour game. -/
namespace TreeThree.TwinRun
open TreeResearch GlobalExchange
open FriedmanOrderBridge (TREE)
open NativeBranches (real)
open FundingShapes (Bi)
open T5Wide (Open)
open Band (Play)
open GoucherRuns (weak weakGrow)
open MarkerGrowth (iterate)
open PureFinal (width allowance)
open WidthBoost (jump height rowTwo available equality core pairs prepend Series
  onePlay descend)
open Repeated (climb)

variable {p Y : Small.Bi} {w : Bi} {x t k : Nat}

noncomputable def lower := iterate jump (steps+1) PureFinal.lower

/-- A reusable budget transfer. Any width-three play of adequate length
can fund the initial two replays and then k pairs. -/
theorem budget (r : Shift.Order p Y w) (room : 21+width+4*k ≤ t) :
    ∃ n, Play (Series p Y w 1 (2*k+2)) t n ∧
      iterate jump k PureFinal.lower + 6 ≤ t+n := by
  let b := core + weak PureFinal.count
  have fit : 10+width+6+2*(2*k+1) ≤ t := by omega
  have fit' : 15+width+allowance+6+2*(2*k) ≤ t+allowance := by omega
  have first := rowTwo r PureFinal.loaded fit
  have second := rowTwo r available fit'
  have eq : PureFinal.lower = 14+width+allowance+b := by
    rw [equality]
    unfold b core PureFinal.count
    omega
  have space : PureFinal.lower + 6 + 4*k ≤ t+allowance+b := by omega
  obtain ⟨n,tail,margin⟩ := pairs r Repeated.bottom space
  have full := prepend r.payload (.inl rfl) first (prepend r.payload (.inl rfl) second tail)
  exact ⟨_,full,by change _ ≤ t+(allowance+(b+n)); omega⟩

theorem roll {m : Nat} (r : Shift.Order p Y w)
    (play : Play (WidthBoost.Wide p Y w 3) 10 m) (room : 21+width+4*k ≤ 10+m) :
    iterate jump k PureFinal.lower + peak (iterate jump k PureFinal.lower) Open ≤
      10 + Twin.marked p Y w 10 := by
  obtain ⟨n,blocks,margin⟩ := budget r room
  let y := iterate jump k PureFinal.lower
  have wide := WidthBoost.below r.payload play blocks
  have fit : y+5 ≤ 10+(m+n) := by unfold y; omega
  obtain ⟨xs,ok,len,good⟩ := descend r.payload wide (onePlay r fit)
  have run : TreeLegal 10 (xs.map real) :=
    transfer real (fun e => (NativeBranches.exact ..).mpr e) (fun _ => Nat.le_refl _) ok
  have limit : (xs.map real).length ≤ Twin.marked p Y w 10 := by
    apply (peakSpec ..).2 _ run
    intro T h
    obtain ⟨X,d,rfl⟩ := List.mem_map.mp h
    exact (good X d).1
  rw [List.length_map] at limit
  change y + peak y Open ≤ _
  omega

theorem finish {m : Nat} (r : Shift.Order p Y w)
    (play : Play (WidthBoost.Wide p Y w 3) 10 m) (room : 21+width+4*k ≤ 10+m) :
    iterate jump (k+1) PureFinal.lower ≤ TREE 3 := by
  let y := iterate jump k PureFinal.lower
  have h : 30 ≤ y := Repeated.bottom.trans (Repeated.jumps Repeated.bottom k)
  have le : y+WidthBoost.credit y ≤ 10+Twin.marked p Y w 10 :=
    (Nat.add_le_add_left (WidthBoost.firstBlock h) _).trans (roll r play room)
  have tail := (WidthBoost.secondBlock h).trans (FundingTail.peakMono _ le)
  have g : WidthBoost.coreCount y + 1 ≤
      10+Twin.marked p Y w 10 + peak (10+Twin.marked p Y w 10) DGoal.Safe := by
    unfold WidthBoost.coreCount
    omega
  have l := FundingTail.peakMono (fun _ : Tree 1 => True) g
  rw [Twin.formula r,SafeGrowth.last]
  change WidthBoost.coreCount y + weak (WidthBoost.coreCount y) ≤ _
  unfold PureJump.total weak
  omega

theorem lengthLarge : 4*width ≤ length :=
  WidthBoost.ample.trans (iterateMono (by have := ample; omega) (by decide))

theorem lowerBound : lower ≤ TREE 3 := by
  apply finish (k:=steps) UpperGhost.order (start UpperGhost.order)
  have := lengthLarge
  have := WidthBoost.nine
  unfold steps
  omega

theorem improves {a b : Nat} (pos : 0 < a) (le : WidthBoost.steps+a ≤ steps)
    (init : 0 < b) (cap : b ≤ Repeated.newLow) : iterate climb a b < lower := by
  let n := steps - WidthBoost.steps
  have big : 30 ≤ Repeated.newLow :=
    Repeated.bottom.trans (Repeated.jumps Repeated.bottom (WidthBoost.steps+1))
  have eq : lower = iterate jump n Repeated.newLow := by
    unfold lower Repeated.newLow
    rw [←SafeGrowth.plus,show WidthBoost.steps+1+n = steps+1 by unfold n; omega]
  have h := Repeated.follow init big cap (show a-1 ≤ n-1 by unfold n; omega)
  rw [Nat.sub_add_cancel pos,Nat.sub_add_cancel (show 1 ≤ n by unfold n; omega)] at h
  rwa [eq]

theorem oldLarge : 30 ≤ Repeated.newLow :=
  Repeated.bottom.trans (Repeated.jumps Repeated.bottom (WidthBoost.steps+1))

theorem improvement :
    iterate climb (iterate weak height WidthBoost.steps) Repeated.newLow < lower := by
  have n := Repeated.enough
  have b := CapHeight.plenty
  have c := GoucherRuns.iterGrow weak weakGrow height WidthBoost.steps
  exact improves (by omega) growth (by have := oldLarge; omega) le_rfl

theorem comparison :
    iterate climb (iterate weak height WidthBoost.steps) Repeated.newLow < lower ∧
    lower ≤ TREE 3 := ⟨improvement,lowerBound⟩

#print axioms finish
#print axioms comparison
end TreeThree.TwinRun
