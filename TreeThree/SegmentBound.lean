import TreeThree.SegmentPlay
import TreeThree.SegmentCompare
import TreeThree.SegmentJoin

/-!
A drop in the number of boundaries permits a restart with a new input.
Spend the resulting two-colour history before the final weak-tree game.
-/
namespace TreeThree.Segment
open TreeResearch GlobalExchange GoucherRuns FundingTail
open Spine (N opening splitSlot firstSix sixLegal sixMem avoidSixSplit)
open NativeBranches (real)
open FriedmanOrderBridge (TREE)

noncomputable def cascade : Nat → Nat → Nat
  | 0,x => G 0 4 x
  | r+1,x => cascade r (G (r+1) 4 x)

theorem resets (r x t : Nat) (fit : 2*x+4*r+8 ≤ t) :
    ∃ xs, Spine.Run t xs ∧ 2*cascade r x ≤ xs.length ∧
      ∀ T∈xs, ∃ j, j ≤ r ∧ Form j 4 T := by
  induction r generalizing x t with
  | zero =>
    obtain ⟨xs,ok,len,form⟩ := realize 0 4 x t (by omega)
    exact ⟨xs,ok,len,fun T h => ⟨0,Nat.le_refl _,form T h⟩⟩
  | succ r ih =>
    obtain ⟨us,ok,len,form⟩ := realize (r+1) 4 x t (by omega)
    obtain ⟨vs,good,longer,after⟩ := ih (G (r+1) 4 x) (t+us.length) (by omega)
    have full := DecimalExchange.join ok good (by
      intro S hs T ht cmp
      obtain ⟨j,le,h⟩ := after T ht
      have := order (form S hs) h cmp
      omega)
    refine ⟨_,full,by rw [List.length_append,cascade]; omega,?_⟩
    intro T ht
    rcases List.mem_append.mp ht with h|h
    · exact ⟨r+1,Nat.le_refl _,form T h⟩
    · obtain ⟨j,le,hj⟩ := after T h
      exact ⟨j,by omega,hj⟩

noncomputable def count := 7 + f 6 + 2*cascade N N

theorem colour : count+1 ≤ W := by
  obtain ⟨xs,ok,len,form⟩ := opening splitSlot rfl
  obtain ⟨ys,play,longer,after⟩ := resets N N (8+xs.length) (by unfold N; omega)
  have mapped : TreeLegal (8+xs.length) (ys.map real) :=
    transfer real (fun e => (NativeBranches.exact ..).mpr e) (fun _ => Nat.le_refl _) play
  have post := DecimalExchange.join ok mapped (by
    intro S hs T ht cmp
    obtain ⟨a,b,pos,X,rfl⟩ := form S hs
    obtain ⟨U,hu,rfl⟩ := List.mem_map.mp ht
    obtain ⟨j,_,h⟩ := after U hu
    exact avoidSplit pos h ((NativeBranches.exact ..).mpr cmp))
  have full := DecimalExchange.join sixLegal
    (show TreeLegal (2+(firstSix.map real).length) (xs++ys.map real) from post) (by
      intro S hs T ht cmp
      obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hs
      rcases List.mem_append.mp ht with h|h
      · obtain ⟨a,b,_,X,rfl⟩ := form T h
        exact avoidSixSplit hP ((NativeBranches.exact ..).mpr cmp)
      · obtain ⟨U,hu,rfl⟩ := List.mem_map.mp h
        obtain ⟨j,_,shape⟩ := after U hu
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
      obtain ⟨j,_,shape⟩ := after U hu
      exact shape.mark)
  have six : (firstSix.map real).length = 6 := rfl
  rw [List.length_append,List.length_append,six,List.length_map] at cap
  unfold W count
  omega

theorem lower : count + weak count ≤ TREE 3 := by
  rw [FriedmanOrderBridge.TREE_eq_native]
  have cap := protect (fun _ => True)
  have tail := FundingTail.peakMono (fun _ : Tree 1 => True) colour
  have room := colour
  unfold weak
  omega

theorem cascade_ge (r x : Nat) (hx : 1 ≤ x) : F r x ≤ cascade r x := by
  induction r generalizing x with
  | zero => exact G_ge 0 4 x hx
  | succ r ih =>
    have first := G_ge (r+1) 4 x hx
    have pos := (hx.trans (F_ge (r+1) x hx)).trans first
    exact first.trans ((F_ge r _ pos).trans (ih _ pos))

theorem comparison :
    Spine.count + weak Spine.count < F N N ∧ F N N ≤ cascade N N ∧
    cascade N N < count + weak count ∧ count + weak count ≤ TREE 3 := by
  have lo := weakGrow 8
  have hi := Spine.seed
  exact ⟨beatsSpine, cascade_ge N N (by omega), by unfold count; omega, lower⟩

#print axioms resets
#print axioms colour
#print axioms lower
#print axioms comparison
end TreeThree.Segment
