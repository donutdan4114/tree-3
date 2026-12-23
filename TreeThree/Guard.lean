import TreeThree.GuardFinish

/-! A guarded sequence of diagonal sweeps on the previous complete
score plus the improved opening credit. -/
namespace TreeThree.Guard
open TreeResearch GlobalExchange GoucherRuns FundingTail
open FundingShapes (Bi)
open Spine (splitSlot firstSix sixLegal sixMem avoidSixSplit)
open NativeBranches (real Enters)
open FriedmanOrderBridge (TREE)
open MarkerGrowth (iterate)

variable {S T : Bi}

theorem Safe.split {a b : Nat} {X : NativeComb.Mono} (s : Safe S) (pos : 0 < a+b) :
    ¬ Enters (Spine.splitTree a b X) S := by
  rcases s with ⟨_,_,_,c⟩|h
  · exact c.avoidSplit pos
  · exact Band.avoidSplit pos h

theorem Safe.six (s : Safe S) (mem : T ∈ firstSix) : ¬ Enters T S := by
  rcases s with ⟨_,_,_,c⟩|h
  · exact c.avoidSix mem
  · exact Band.avoidSix mem h

theorem Safe.mark (s : Safe S) : hasB (real S) := by
  rcases s with ⟨_,_,_,c⟩|h
  · exact c.mark
  · exact h.mark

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
    exact Safe.split (after U hu) pos ((NativeBranches.exact ..).mpr cmp))
  have full := DecimalExchange.join sixLegal
    (show TreeLegal (2+(firstSix.map real).length) (xs++ys.map real) from post) (by
      intro S hs T ht cmp
      obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hs
      rcases List.mem_append.mp ht with h|h
      · obtain ⟨a,b,_,X,rfl⟩ := form T h
        exact avoidSixSplit hP ((NativeBranches.exact ..).mpr cmp)
      · obtain ⟨U,hu,rfl⟩ := List.mem_map.mp h
        exact Safe.six (after U hu) hP ((NativeBranches.exact ..).mpr cmp))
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

theorem waveFloor (n x : Nat) (lo : 2 ≤ x) : wave 0 x ≤ wave n x := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact ih.trans (waveMany n x _ (lo.trans (waveGain n x lo)))

theorem firstWave : wave K seed ≤ result := by
  have n := large.2.2.2.1
  have lo := seedSize.1
  have h := roundsGain (K-2) (wave K seed) (by have := waveGain K seed (by omega); omega)
  unfold result
  rw [show K-1=K-2+1 by omega,rounds,show K-2+2=K by omega]
  exact h

theorem distance :
    prior * 2^prior ≤ seed * 2^seed ∧
    seed * 2^seed < iterate Spine.twos seed seed ∧
    iterate Spine.twos seed seed ≤ iterate (Band.op seed weak) seed seed ∧
    iterate (Band.op seed weak) seed seed ≤ wave 0 seed ∧
    wave 0 seed ≤ wave K seed ∧ wave K seed ≤ result ∧
    result ≤ wave 0 result ∧ wave 0 result < count ∧
    count < count + weak count ∧ count + weak count ≤ TREE 3 := by
  have low := seedSize.1
  have le : prior ≤ seed := Nat.le_add_right _ _
  have more := roundsGain (K-1) seed (by omega)
  have big : 2 ≤ result := Nat.le_trans (by omega) more
  have extra := weakGrow (wave 0 result)
  have final := weakGrow count
  exact ⟨Nat.mul_le_mul le (Nat.pow_le_pow_right (by decide) le),
    Spine.doubling (by omega),Band.towersLe (by omega) (by omega) _,
    AfterBand.repeated seed seed (by omega),waveFloor _ _ (by omega),firstWave,
    waveGain _ _ big,by unfold count length; omega,by omega,lower⟩

theorem comparison :
    AfterBand.count + weak AfterBand.count < count + weak count ∧ count + weak count ≤ TREE 3 := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := distance
  have le : prior ≤ prior * 2^prior := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  change prior < _ ∧ _
  exact ⟨by omega,j⟩

#print axioms colour
#print axioms lower
#print axioms distance
#print axioms comparison
end TreeThree.Guard
