import TreeThree.ShiftTaxPlay

/-! The reserved two-green tag can be spent at the start of the play.
Every tree in this prefix contains it. No later tree does. -/
namespace TreeThree.ShiftTax
open TreeResearch GlobalExchange SafePair
open NativeBranches (real Enters)
open NativeAddresses (present)
open SafeGrowth (gain rise Low)
open EChain (tag)
open MarkerGrowth (iterate)
open Bracket (score)
open DGoal (Safe)

def Front (T : Small.Bi) := Safe T ∧ Small.E (real (tag 2)) T

theorem frontWrap {T : Small.Bi} (a : Front T) (U : Tree 1) : Front (wrap T U) := by
  refine ⟨good (represent a.1) _,?_⟩
  obtain ⟨f⟩ := a.2
  obtain ⟨g⟩ := (DModel.original a.1.1.1).1
  have side : Enters (data T) (pair (data T) (present U)) :=
    EJ.rootChild (n:=2) (a:=fun i =>
      if i.val = 0 then data T else FundingShapes.pureC (present U)) 0
  obtain ⟨h⟩ := (NativeBranches.exact ..).mp side
  exact ⟨h.comp (g.comp f)⟩

theorem frontSeed : 1 ≤ peak 8 Front := by
  let z := real (tag 2)
  have h : Front z := ⟨DModel.safe (EJ.hasRoot _) (DModel.limitedTag le_rfl),
    (NativeBranches.exact ..).mp (EChain.self _)⟩
  exact (peakSpec 8 Front).2 [z] ⟨by decide,by simp,trivial⟩
    (by intro T m; simp at m; exact m.symm ▸ h)

theorem frontStep {n t : Nat} (pos : 0 < n) (h : n ≤ peak t Front) :
    gain n ≤ peak (t+3) Front := by
  obtain ⟨xs,ok,all,len⟩ := (peakSpec t Front).1
  obtain ⟨ys,play,more,tr⟩ := SafeGrowth.replay (k:=t+3) (x:=1) ok
    (fun T m => (all T m).1) (by decide) (by omega)
  have hi := (peakSpec (t+3) Front).2 ys play (by
    intro Y m
    obtain ⟨T,v,U,rfl⟩ := tr Y m
    exact frontWrap (all T v) U)
  have enough : gain xs.length ≤ ys.length := more (by intro e; rw [e] at len; simp at len; omega)
  rcases Nat.eq_or_lt_of_le (show n ≤ xs.length by omega) with e|lt
  · rw [e]; exact enough.trans hi
  exact (SafeGrowth.strict lt).le.trans (enough.trans hi)

theorem frontRepeat {n t : Nat} (pos : 0 < n) (h : n ≤ peak t Front) (d : Nat) :
    iterate gain d n ≤ peak (t+3*d) Front := by
  induction d generalizing n t with
  | zero => exact h
  | succ d ih =>
    rw [iterate,show t+3*(d+1) = t+3+3*d by omega]
    exact ih (pos.trans (rise n)) (frontStep pos h)

def bill (x : Nat) := iterate score x x

theorem billMany (x : Nat) : x ≤ bill x :=
  DoubleTax.iterCount Bracket.grows (Nat.zero_le _)

theorem billMono : Monotone bill := by
  intro x y h
  exact (SafeGrowth.iterMono (g:=score) (fun e => Bracket.mono e) x h).trans
    (DoubleTax.iterCount Bracket.grows h)

theorem billGain {x : Nat} (hx : 40 ≤ x) : bill x ≤ gain x := by
  have track (k : Nat) : iterate score k x ≤ iterate UpperIter.raise k x := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [SafeGrowth.last,SafeGrowth.last UpperIter.raise]
      exact Bracket.mono (ih.trans ((Nat.le_add_right _ 6).trans (ClockMath.binaryLarge _).1))
  exact (track x).trans (SelfPaid.diagonalGain hx)

theorem frontLength {x : Nat} (hx : 1000 ≤ x) : bill x ≤ peak x Front := by
  have base : 20 ≤ peak (8+3*20) Front :=
    (show 20 ≤ iterate gain 20 1 by have := GoucherRuns.iterGrow gain rise 20 1; omega).trans
      (frontRepeat (by decide) frontSeed 20)
  have s := BoostNext.gainSteps Hyper.gainFast.1 (Nat.le_refl 20) (x/4)
  have fuel : x ≤ peak (8+3*20+3*(x/4)) Front :=
    (show x ≤ iterate gain (x/4) 20 by omega).trans (frontRepeat (by decide) base _)
  exact (billGain (by omega)).trans
    ((frontStep (by omega) fuel).trans (FundingTail.peakMono _ (by omega)))

theorem concatenate {x : Nat} (hx : 1000 ≤ x) : peak (bill x) Low ≤ peak x Safe := by
  obtain ⟨xs,ok,all,len⟩ := (peakSpec x Front).1
  obtain ⟨ys,play,good,count⟩ := (peakSpec (x+xs.length) Low).1
  have run := DecimalExchange.join ok play (by
    intro X m Y n e
    obtain ⟨f⟩ := (all X m).2
    obtain ⟨g⟩ := e
    exact (good Y n).2 ⟨g.comp f⟩)
  have hi := (peakSpec x Safe).2 _ run (by
    intro T m
    rcases List.mem_append.mp m with a|a
    · exact (all T a).1
    exact (good T a).1)
  rw [List.length_append] at hi
  have h := frontLength hx
  exact (FundingTail.peakMono _ (show bill x ≤ x+xs.length by omega)).trans
    (by rw [← count]; omega)

#print axioms frontLength
#print axioms concatenate
end TreeThree.ShiftTax
