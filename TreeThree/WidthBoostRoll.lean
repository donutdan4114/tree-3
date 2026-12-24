import TreeThree.WidthBoostRows
import TreeThree.WidthBoostMath

/-! Each pair of width-two stages buys a numerical jump. Start with the
old bound and its complete one-colour endgame, then perform as many
jumps as the preceding width-three stages can fund. -/
namespace TreeThree.WidthBoost
open TreeResearch GlobalExchange
open NativeBranches FundingShapes
open T5Wide (Open)
open Band (Play)
open GoucherRuns (weak)
open MarkerGrowth (iterate)
open PureFinal (width allowance count lower)

variable {p Y : Small.Bi} {w : Bi} {x t k : Nat}

theorem pairs (r : Shift.Order p Y w) (large : 30 ≤ x) (fit : x+6+4*k ≤ t) :
    ∃ n, Play (Series p Y w 1 (2*k)) t n ∧ iterate jump k x + 6 ≤ t+n := by
  induction k generalizing x t with
  | zero =>
    refine ⟨0,⟨[],trivial,Nat.le_refl _,by simp⟩,?_⟩
    rw [iterate]
    omega
  | succ k ih =>
    let a := peak x Open
    let b := peak (x+a) Open
    have h := rowTwo r (d:=2*k+1) (t:=t) (x:=x) (Nat.le_refl a) (by omega)
    have g := rowTwo r (d:=2*k) (t:=t+a) (x:=x+a) (Nat.le_refl b) (by omega)
    have le : jump x+1 ≤ x+a+b := loaded large
    have more := gap large
    obtain ⟨n,tail,budget⟩ := ih (x:=jump x) (t:=t+a+b) (by omega) (by omega)
    have full := prepend r.payload (.inl rfl) h (prepend r.payload (.inl rfl) g tail)
    rw [Nat.mul_succ,iterate]
    exact ⟨_,full,by omega⟩

theorem ample : 4*width ≤ length := by
  have grow (x : Nat) (big : 4 ≤ x) : 4*x ≤ 2^x := by
    induction x,big using Nat.le_induction with
    | base => decide
    | succ x _ ih => rw [Nat.pow_succ]; omega
  have cap : width ≤ iterate weak height 0 := by
    have hi : 5 ≤ height := by have := nine; unfold height; omega
    apply Nat.le_trans _ (SafeGrowth.iterSteps GoucherRuns.weakGrow hi)
    have a := GoucherRuns.iterGrow weak GoucherRuns.weakGrow 3 0
    have b : 8 ≤ iterate weak 4 0 := by
      rw [SafeGrowth.last]
      exact ((by decide : 8 ≤ 9).trans nine).trans
        (FundingTail.peakMono _ (Nat.add_le_add_right (by omega) _))
    rw [SafeGrowth.last]
    exact FundingTail.peakMono _ (Nat.add_le_add_right b 1)
  have big : 256 ≤ width := Spine.weakExp 8 (by decide)
  rw [length,SafeGrowth.last]
  exact (grow width (by omega)).trans ((Spine.weakExp _ (by omega)).trans
    (FundingTail.peakMono _ (Nat.add_le_add_right cap 1)))

theorem before (r : Shift.Order p Y w) :
    ∃ n, Play (Series p Y w 1 (2*steps+2)) (10+(2+weak 3+length)) n ∧
      iterate jump steps lower + 6 ≤ 10+(2+weak 3+length)+n := by
  let t := 10+(2+weak 3+length)
  let b := core + weak count
  have a := ample
  have large : 256 ≤ width := Spine.weakExp 8 (by decide)
  have fit : 10+width+6+2*(2*steps+1) ≤ t := by unfold t steps; omega
  have fit' : 15+width+allowance+6+2*(2*steps) ≤ t+allowance := by unfold t steps; omega
  have h := rowTwo r PureFinal.loaded fit
  have g := rowTwo r available fit'
  have eq : lower = 14+width+allowance+b := by
    rw [equality]
    unfold b core PureFinal.count
    omega
  have space : lower + 6 + 4*steps ≤ t+allowance+b := by unfold t steps; omega
  obtain ⟨n,tail,budget⟩ := pairs r (by omega : 30 ≤ lower) space
  have full := prepend r.payload (.inl rfl) h (prepend r.payload (.inl rfl) g tail)
  exact ⟨_,full,by change _ ≤ t+(allowance+(b+n)); omega⟩

theorem roll (r : Shift.Order p Y w) :
    iterate jump steps lower + peak (iterate jump steps lower) Open ≤
      10 + Twin.marked p Y w 10 := by
  obtain ⟨n,blocks,budget⟩ := before r
  let y := iterate jump steps lower
  have wide := below r.payload (tripleStart r) blocks
  have fit : y+5 ≤ 10+(2+weak 3+length+n) := by unfold y; omega
  obtain ⟨xs,ok,len,good⟩ := descend r.payload wide (onePlay r fit)
  have play : TreeLegal 10 (xs.map real) :=
    transfer real (fun e => (NativeBranches.exact ..).mpr e) (fun _ => Nat.le_refl _) ok
  have limit : (xs.map real).length ≤ Twin.marked p Y w 10 := by
    apply (peakSpec ..).2 _ play
    intro T m
    obtain ⟨X,h,rfl⟩ := List.mem_map.mp m
    exact (good X h).1
  rw [List.length_map] at limit
  change y + peak y Open ≤ _
  omega

/-- Even the number of jumps dominates four nested one-colour
maxima at argument eight. -/
theorem many : iterate weak 4 8 ≤ steps := by
  have twelve : 12 ≤ weak 3 := by
    obtain ⟨xs,ok,_,len⟩ := Layers.blocks 0 (Layers.top 4+1) 4
    have cap := (peakSpec 4 (fun _ : TreeResearch.Tree 1 => True)).2 _ ok (fun _ _ => trivial)
    rw [List.length_map] at cap
    have low := MarkerGrowth.closePow (t:=4) (by decide)
    rw [Cascade.close] at low
    change 12 ≤ peak 4 (fun _ : TreeResearch.Tree 1 => True)
    omega
  have h : 4+4 ≤ height := by unfold height; omega
  have enough : 8 ≤ iterate weak 4 0 := by
    rw [SafeGrowth.last]
    have a := GoucherRuns.iterGrow weak GoucherRuns.weakGrow 3 0
    exact ((by decide : 8 ≤ 12).trans twelve).trans
      (FundingTail.peakMono _ (Nat.add_le_add_right (by omega) _))
  have bound : iterate weak 4 8 ≤ iterate weak height 0 := by
    apply Nat.le_trans _ (SafeGrowth.iterSteps GoucherRuns.weakGrow h)
    rw [SafeGrowth.plus]
    exact SafeGrowth.iterMono (g:=weak)
      (fun le => FundingTail.peakMono _ (Nat.add_le_add_right le 1)) 4 enough
  have room (x : Nat) (big : 6 ≤ x) : x*8 ≤ 2^x := by
    induction x,big using Nat.le_induction with
    | base => decide
    | succ x _ ih => rw [Nat.pow_succ]; omega
  have large := GoucherRuns.iterGrow weak GoucherRuns.weakGrow 4 8
  rw [steps,length,SafeGrowth.last weak height 0,Nat.le_div_iff_mul_le (by decide)]
  exact (Nat.mul_le_mul_right 8 bound).trans
    ((room _ (by omega)).trans (Spine.weakExp (iterate weak height 0) (by omega)))

#print axioms many
#print axioms pairs
#print axioms ample
#print axioms roll
end TreeThree.WidthBoost
