import TreeThree.FanGuardStart

/-! A new lower bound for uppercase TREE(3) using independently
resettable multiplicities and heights for each fan width. -/
namespace TreeThree.FanGuard
open TreeResearch GlobalExchange GoucherRuns FundingTail
open Spine (splitSlot firstSix sixLegal sixMem avoidSixSplit)
open NativeBranches (real)
open FriedmanOrderBridge (TREE)
open MarkerGrowth (iterate)
open Guard (q L opening)

noncomputable def count := 5+q+L+length

theorem colour : count + 1 ≤ W := by
  obtain ⟨xs,ok,len,form⟩ := opening
  obtain ⟨ys,play,longer,after⟩ := finish len
  have mapped : TreeLegal (8+xs.length) (ys.map real) :=
    transfer real (fun e => (NativeBranches.exact ..).mpr e) (fun _ => Nat.le_refl _) play
  have post := DecimalExchange.join ok mapped (by
    intro S hs T ht cmp
    obtain ⟨a,b,pos,X,rfl⟩ := form S hs
    obtain ⟨U,hu,rfl⟩ := List.mem_map.mp ht
    exact Limit.split (after U hu) pos ((NativeBranches.exact ..).mpr cmp))
  have full := DecimalExchange.join sixLegal
    (show TreeLegal (2+(firstSix.map real).length) (xs++ys.map real) from post) (by
      intro S hs T ht cmp
      obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hs
      rcases List.mem_append.mp ht with h|h
      · obtain ⟨a,b,_,X,rfl⟩ := form T h
        exact avoidSixSplit hP ((NativeBranches.exact ..).mpr cmp)
      · obtain ⟨U,hu,rfl⟩ := List.mem_map.mp h
        exact Limit.six (after U hu) hP ((NativeBranches.exact ..).mpr cmp))
  have cap := (peakSpec 2 hasB).2 _ full (by
    intro T ht
    rcases List.mem_append.mp ht with h|h
    · obtain ⟨P,hP,rfl⟩ := List.mem_map.mp h
      exact GoucherPre.containsB (sixMem hP)
    rcases List.mem_append.mp h with h|h
    · obtain ⟨a,b,pos,X,rfl⟩ := form T h
      exact splitSlot.mark pos
    · obtain ⟨U,hu,rfl⟩ := List.mem_map.mp h
      exact (after U hu).mark)
  have six : (firstSix.map real).length = 6 := rfl
  rw [List.length_append,List.length_append,six,List.length_map] at cap
  unfold W count
  omega

theorem lower : count + weak count ≤ TREE 3 := by
  rw [FriedmanOrderBridge.TREE_eq_native]
  have cap := protect (fun _ => True)
  have col := colour
  have tail := FundingTail.peakMono (fun _ : Tree 1 => True) col
  unfold weak
  omega

theorem level {a b x : Nat} (ab : a ≤ b) (lo : 2≤x) : power a x ≤ power b x := by
  induction b, ab using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ b _ ih => exact ih.trans (powerStep b x lo)

theorem first (x : Nat) (lo : 2≤x) : Guard.wave x x ≤ power 1 x := by
  rw [← oldWave]
  exact boostFirst (powerRise 0) x lo

theorem distance :
    prior * 2^prior < iterate Spine.twos prior prior ∧
    iterate Spine.twos prior prior ≤ iterate (Band.op prior weak) prior prior ∧
    iterate (Band.op prior weak) prior prior ≤ Guard.wave 0 prior ∧
    Guard.wave 0 prior ≤ Guard.wave prior prior ∧
    Guard.wave prior prior ≤ power 1 prior ∧
    power 1 prior ≤ power (depth-1) prior ∧
    power (depth-1) prior ≤ wave (power (depth-1)) prior prior ∧
    wave (power (depth-1)) prior prior ≤ result ∧ result < count ∧
    count < count + weak count ∧ count + weak count ≤ TREE 3 := by
  obtain ⟨d,_,_,lo,_⟩ := sizes
  have two : 2 ≤ prior := by omega
  have rise := powerRise (depth-1)
  have start := boostFirst rise prior two
  have top : wave (power (depth-1)) prior prior ≤ result := by
    unfold result
    conv => rhs; rw [show depth = depth-1+1 by omega]
    exact start
  have more := weakGrow result
  have endgame := weakGrow count
  exact ⟨Spine.doubling (by omega),Band.towersLe (by omega) (by omega) _,
    AfterBand.repeated prior prior two,Guard.waveFloor prior prior two,first _ two,
    level (by omega) two,waveFloor rise _ _ two,top,by unfold count length; omega,
    by omega,lower⟩

theorem comparison :
    Guard.count + weak Guard.count < count + weak count ∧ count + weak count ≤ TREE 3 := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k⟩ := distance
  have le : prior ≤ prior * 2^prior := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  change prior < _ ∧ _
  exact ⟨by omega,k⟩

#print axioms colour
#print axioms lower
#print axioms distance
#print axioms comparison
end TreeThree.FanGuard
