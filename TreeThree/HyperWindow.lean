import TreeThree.CapFinal

/-! Project a new colour-game count to the successive starting budgets.
A count beyond the previous monochrome continuation lets the binary
recurrence apply a complete comb game to the previous budget. -/
namespace TreeThree.HyperWindow
open ClockMath GoucherRuns
open MultiOrder (W)
open BinarySplit (v)
open FriedmanOrderBridge (TREE)
open Bracket (score)
open DiagonalNext (count wLow vLow uLow)
open PhaseBounds (forward)

def startW (c : Nat) := c + 1
noncomputable def startV (c : Nat) :=
  max (ternary (startW c)) (startW c + weak (startW c - 4))
noncomputable def startU (c : Nat) :=
  max (max uLow (Window.floorAt c)) (binary (startV c))

variable {c : Nat}

private theorem weakMono {x y : Nat} (le : x ≤ y) : weak x ≤ weak y :=
  FundingTail.peakMono _ (Nat.add_le_add_right le _)

theorem gainW (large : count + weak count < c) : wLow + 4 ≤ startW c := by
  have := DiagonalNext.early
  have := weakGrow count
  unfold wLow startW
  omega

private theorem twice {y : Nat} (large : 3 < y) : 3 + 2*ternary (y-3) ≤ ternary y := by
  have eq : ternary y = 3 + Cascade.close (binary (ternary (y-3))) := by
    rw [ternary,nest,if_pos large]
  rw [eq]
  exact Nat.add_le_add_left (pairLarge _) _

/-- The previous ternary bound and the new count both fit within
the argument of the final ternary step. -/
theorem reserve (large : count + weak count < c) : 2 * max c vLow ≤ startV c := by
  have early : 8 ≤ c := by have := DiagonalNext.early; omega
  have m : c ≤ ternary (startW c - 3) := by
    have h := twice (show 3 < startW c - 3 by unfold startW; omega)
    have l := (ternaryLarge (startW c - 3 - 3)).1
    unfold startW at *
    omega
  have left := ternaryMono (show wLow ≤ startW c - 3 by have := gainW large; omega)
  have right : wLow + weak (wLow-4) ≤ c := by
    have le := weakMono (show wLow-4 ≤ count by unfold wLow; omega)
    unfold wLow at *
    omega
  have prev : vLow ≤ ternary (startW c - 3) := Nat.max_le.mpr ⟨left,right.trans m⟩
  have l := Nat.mul_le_mul_left 2 (Nat.max_le.mpr ⟨m,prev⟩)
  have hi := twice (show 3 < startW c by unfold startW; omega)
  exact l.trans ((Nat.le_add_left _ _).trans (hi.trans (Nat.le_max_left _ _)))

theorem gainV (large : count + weak count < c) : vLow + 4 ≤ startV c := by
  have := reserve large
  have := DiagonalNext.early
  omega

/-- Both noncomb constructions used in the window are already legal
one-colour plays at the original budget. -/
theorem noncomb {x : Nat} (hx : 8 ≤ x) :
    Bootstrap.noncomb (x-2) (x+1) ≤ x + weak x + 1 := by
  let d := Amplify.depth (x-2)
  have fit : 4+12*d+d ≤ x+1 := by unfold d Amplify.depth; omega
  have cap := (GlobalExchange.peakSpec (x+1) (fun _ : TreeResearch.Tree 1 => True)).2
  apply Nat.max_le.mpr
  constructor
  · obtain ⟨xs,h,_,len⟩ := Cascade.native (Amplify.depth (x+1-3)) (x+1)
      (by unfold Amplify.depth; omega)
    have b := cap _ h (fun _ _ => trivial)
    rw [List.length_map] at b
    unfold weak
    omega
  obtain ⟨xs,h,_,len⟩ := Amplify.construct d d
  have good : TreeResearch.TreeLegal (x+1) (xs.map Amplify.output) :=
    TreeResearch.transfer Amplify.output (fun e => (NativeBranches.exact ..).mpr e)
      (fun _ => Nat.le_refl _) (TreeResearch.relax h fit)
  have b := cap _ good (fun _ _ => trivial)
  rw [List.length_map,len] at b
  change x+1 + Amplify.length d d ≤ _
  unfold weak
  omega

theorem previous {x : Nat} (hx : 8 ≤ x) (le : x + weak x < c) :
    Window.floorAt x ≤ max c Bracket.low := by
  have a := noncomb hx
  have b := (Bracket.inverse (show 7 ≤ x+weak x-1 by omega)
    (Bracket.last (x+weak x-1))).mpr (Nat.le_refl _)
  have d := Bracket.grows (Bracket.last (x+weak x-1))
  have k : Bracket.last (x+weak x-1)+1 ≤ c := by omega
  exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_max_right _ _,
    (a.trans le).trans (Nat.le_max_left _ _)⟩,k.trans (Nat.le_max_left _ _)⟩

theorem prior (large : count + weak count < c) : Window.floorAt count ≤ max c vLow := by
  have old : Bracket.low ≤ vLow := (Nat.le_max_left _ _).trans
    ((Nat.le_max_left _ _).trans DiagonalNext.previousAtV)
  exact (previous DiagonalNext.early large).trans (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
    old.trans (Nat.le_max_right _ _)⟩)

theorem previousAtV (large : count + weak count < c) :
    Window.floorAt count + 4 ≤ startV c := by
  have h := prior large
  have := DiagonalNext.early
  have cap := reserve large
  omega

theorem initial : 10 ≤ uLow := ScoreGrowth.start.trans DiagonalNext.retain

private theorem fitMax {x y z t : Nat} (lt : x < max (max x y) z) (a : y ≤ t) (b : z ≤ t) :
    max (max x y) z ≤ t := by omega

theorem nextBudget (large : count + weak count < c) :
    score uLow + 5 ≤ startU c := by
  have gain := gainV large
  have prior := previousAtV large
  have rec := binaryMono (show vLow ≤ startV c - 4 by omega)
  have cap := (binaryLarge (startV c - 4)).1
  have prev : Window.floorAt count ≤ binary (startV c - 4) :=
    (show Window.floorAt count ≤ startV c - 4 by omega).trans cap
  have old : uLow ≤ binary (startV c - 4) := fitMax DiagonalNext.strictU prev rec
  have m := closeMono old
  rw [←ExtraCap.scoreClose (by have := initial; omega)] at m
  have big : 4 < startV c := by
    have h := DiagonalNext.gainV
    omega
  apply le_trans _ (Nat.le_max_right _ _)
  have eq : binary (startV c) = 4 + Cascade.close (binary (startV c-4)) := by
    rw [binary,nest,if_pos big]
  omega

theorem project (large : count + weak count < c) (colour : c+1 ≤ FundingTail.W) :
    (wLow + 4 ≤ startW c ∧ startW c ≤ W 0) ∧
    (vLow + 4 ≤ startV c ∧ startV c ≤ v 0) ∧
    (score uLow + 5 ≤ startU c ∧ startU c ≤ TREEn.u 0) ∧
    c + weak c ≤ score (startU c) ∧
    CapIter.diagonal (score uLow) < score (startU c) ∧ score (startU c) ≤ TREE 3 := by
  have early : 8 ≤ c := by have := DiagonalNext.early; omega
  have w : startW c ≤ W 0 := colour.trans (MultiOrder.funded 0)
  have v0 : startV c ≤ v 0 := Nat.max_le.mpr
    ⟨(ternaryMono w).trans (forward 0).1,
      (Nat.add_le_add w (weakMono (Nat.sub_le_sub_right w 4))).trans (Ternary.bound 0)⟩
  have u : startU c ≤ TREEn.u 0 := Nat.max_le.mpr
    ⟨Nat.max_le.mpr ⟨DiagonalNext.floorU,(Window.fit early colour).1⟩,
      (binaryMono v0).trans (forward 0).2⟩
  have floor : Window.floorAt c ≤ startU c :=
    (Nat.le_max_right _ _).trans (Nat.le_max_left _ _)
  have jump := nextBudget large
  exact ⟨⟨gainW large,w⟩,⟨gainV large,v0⟩,⟨jump,u⟩,
    (Window.sandwich early colour).2.1.trans (Bracket.mono floor),
    (CapIter.jump initial).trans_le (Bracket.mono (by omega)),
    (Bracket.mono u).trans_eq Bracket.formula.symm⟩

private theorem cycle {y : Nat} (lo : 10 ≤ binary y) (pos : 0 < y) :
    CapIter.diagonal (score (binary y)) < score (binary (y+4)) := by
  have eq : binary (y+4) = 4 + Cascade.close (binary y) := by
    conv => lhs; rw [binary,nest,if_pos (by omega),Nat.add_sub_cancel]
    rfl
  apply (CapIter.jump lo).trans_le
  apply Bracket.mono
  rw [ExtraCap.scoreClose (by omega),eq]
  exact Nat.le_add_left _ _

private theorem cycles {x y : Nat} (lo : 10 ≤ x) (pos : 0 < y)
    (fit : x ≤ binary y) (k : Nat) :
    MarkerGrowth.iterate CapIter.diagonal k (score x) ≤ score (binary (y+4*k)) := by
  induction k with
  | zero => simpa [MarkerGrowth.iterate] using Bracket.mono fit
  | succ k ih =>
    rw [SafeGrowth.last,Nat.mul_succ,←Nat.add_assoc]
    have large := lo.trans (fit.trans (binaryMono (Nat.le_add_right y (4*k))))
    exact (CapIter.diagonalMono ih).trans (cycle large (by omega)).le

theorem iterateBound {x y v u k : Nat} (lo : 10 ≤ x) (pos : 0 < y)
    (fit : x ≤ binary y) (base : x < u) (cap : binary v ≤ u) (room : y+4*k ≤ v) :
    MarkerGrowth.iterate CapIter.diagonal k (score x) < score u := by
  cases k with
  | zero => exact Bracket.strict (by omega) base
  | succ k =>
    have h := cycles lo pos fit k
    have large := lo.trans (fit.trans (binaryMono (Nat.le_add_right y (4*k))))
    have last := cycle large (by omega)
    have top : y+4*k+4 ≤ v := by omega
    rw [SafeGrowth.last]
    exact ((CapIter.diagonalMono h).trans_lt last).trans_le
      (Bracket.mono ((binaryMono top).trans cap))

/-- Each group of four unused units advances the diagonal once.
At least half the new ternary starting budget can be spent this way. -/
theorem many {k : Nat} (large : count + weak count < c) (room : 8*k ≤ startV c) :
    MarkerGrowth.iterate CapIter.diagonal k (score uLow) < score (startU c) := by
  have fit : uLow ≤ binary (max c vLow) := fitMax DiagonalNext.strictU
    ((prior large).trans (binaryLarge _).1) (binaryMono (Nat.le_max_right _ _))
  have pos : 0 < max c vLow := (show 0 < c by omega).trans_le (Nat.le_max_left _ _)
  have base : uLow < startU c := (Bracket.grows uLow).trans_lt
    (lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 5)) (nextBudget large))
  have cap : binary (startV c) ≤ startU c := Nat.le_max_right _ _
  exact iterateBound initial pos fit base cap (by have := reserve large; omega)

theorem rounds {k : Nat} (large : count + weak count < c) (room : 4*k ≤ c) :
    MarkerGrowth.iterate CapIter.diagonal k (score uLow) < score (startU c) :=
  many large (by have := reserve large; omega)

#print axioms many
#print axioms rounds
#print axioms previousAtV
#print axioms nextBudget
#print axioms project
end TreeThree.HyperWindow
