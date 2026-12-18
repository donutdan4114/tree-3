import TreeThree.SpineJoin
import TreeThree.SpineReset

/-!
The turn-eight fork blocks finance a variable depth. Each subsequent
drop in the number of long branches permits a new, larger depth.
Finish with a completely monochromatic history.
-/
namespace TreeThree.Spine
open TreeResearch GlobalExchange GoucherRuns GoucherShape FundingTail
open NativeBranches (real)
open MarkerGrowth (iterate)
open FriedmanOrderBridge (TREE)

noncomputable def N := f 6 / 6
noncomputable def rounds := iterate H (N+2) N
noncomputable def count := 7 + f 6 + 4*rounds

theorem seed : weak 8 ≤ N := by
  have low : 7+3 ≤ f 3 := iterGrow weak weakGrow 3 7
  have fourLow : 7+4 ≤ f 4 := iterGrow weak weakGrow 4 7
  have fiveLow : 7+5 ≤ f 5 := iterGrow weak weakGrow 5 7
  have m : weak 8 ≤ f 4 := mono 0 (show 8 ≤ f 3 by omega)
  have a : 4*f 4 + 6 ≤ f 5 := four (f 4) (by omega)
  have b : 4*f 5 + 6 ≤ f 6 := four (f 5) (by omega)
  unfold N
  omega

theorem colour : count+1 ≤ W := by
  have small := weakGrow 8
  have hp := seed
  obtain ⟨xs,ok,len,form⟩ := opening splitSlot rfl
  obtain ⟨ys,play,longer,after⟩ := resets (N+1) N (8+xs.length) (by omega) (by unfold N; omega)
  have mapped : TreeLegal (8+xs.length) (ys.map real) :=
    transfer real (fun e => (NativeBranches.exact ..).mpr e) (fun _ => Nat.le_refl _) play
  have post := DecimalExchange.join ok mapped (by
    intro S hs T ht cmp
    obtain ⟨a,b,pos,X,rfl⟩ := form S hs
    obtain ⟨U,hu,rfl⟩ := List.mem_map.mp ht
    obtain ⟨j,d,_,h⟩ := after U hu
    exact avoidSplit pos h ((NativeBranches.exact ..).mpr cmp))
  have full := DecimalExchange.join sixLegal
    (show TreeLegal (2+(firstSix.map real).length) (xs++ys.map real) from post) (by
      intro S hs T ht cmp
      obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hs
      rcases List.mem_append.mp ht with h|h
      · obtain ⟨a,b,_,X,rfl⟩ := form T h
        exact avoidSixSplit hP ((NativeBranches.exact ..).mpr cmp)
      · obtain ⟨U,hu,rfl⟩ := List.mem_map.mp h
        obtain ⟨j,d,_,shape⟩ := after U hu
        exact avoidSix hP shape ((NativeBranches.exact ..).mpr cmp))
  have cap := (peakSpec 2 hasB).2 _ full (by
    intro T ht
    rcases List.mem_append.mp ht with h|h
    · obtain ⟨P,hP,rfl⟩ := List.mem_map.mp h
      exact GoucherPre.containsB (sixMem hP)
    rcases List.mem_append.mp h with h|h
    · obtain ⟨a,b,pos,X,rfl⟩ := form T h
      exact splitSlot.mark pos
    · obtain ⟨U,hu,rfl⟩ := List.mem_map.mp h
      obtain ⟨j,d,_,shape⟩ := after U hu
      exact shape.mark)
  have six : (firstSix.map real).length = 6 := rfl
  rw [List.length_append,List.length_append,six,List.length_map] at cap
  change 4*rounds ≤ ys.length at longer
  unfold W count
  omega

theorem lower : count + weak count ≤ TREE 3 := by
  rw [FriedmanOrderBridge.TREE_eq_native]
  have cap := protect (fun _ => True)
  have tail := FundingTail.peakMono (fun _ : Tree 1 => True) colour
  have room := colour
  unfold weak
  omega

private theorem later (m x : Nat) : x ≤ iterate H m x := by
  induction m generalizing x with
  | zero => exact Nat.le_refl _
  | succ m ih => exact (grows x x).trans (ih (H x))

/-- Both comparisons hold already after one application of H. -/
theorem comparison :
    Surplus.S + 20 + weak (Surplus.S + 20) < H N ∧
    D 2 (D 1 (weak 8)) < H N ∧
    H N ≤ rounds ∧ rounds < count + weak count ∧ count + weak count ≤ TREE 3 := by
  have lo := weakGrow 8
  have hi := seed
  exact ⟨surplus (by omega) hi, deedlit (by omega) hi, later (N+1) (H N),
    by unfold count; omega, lower⟩

#print axioms seed
#print axioms colour
#print axioms lower
#print axioms comparison
end TreeThree.Spine
