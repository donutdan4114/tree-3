import TreeThree.HighFanStart
import TreeThree.Small

/-! Lower bound by renewed unary guard heights and resettable multiplicities. -/
namespace TreeThree.HighFan
open TreeResearch GlobalExchange GoucherRuns FundingTail
open Spine (firstSix sixLegal sixMem)
open NativeBranches (real)
open FriedmanOrderBridge (TREE)
open MarkerGrowth (iterate)

noncomputable def count := 14+depth+length

theorem tail : ∃ xs : List Small.Bi, TreeLegal 8 xs ∧ count-7 ≤ xs.length ∧
    ∀ T∈xs, hasB T ∧ ∀ P∈firstSix, ¬ Small.E (real P) T := by
  obtain ⟨xs,ok,len,form⟩ := opening
  have fits : 15+depth ≤ 8+xs.length := by change 7+depth ≤ xs.length at len; omega
  obtain ⟨ys,play,longer,after⟩ := finish fits
  have mapped : TreeLegal (8+xs.length) (ys.map real) :=
    transfer real (fun e => (NativeBranches.exact ..).mpr e) (fun _ => Nat.le_refl _) play
  have post := DecimalExchange.join ok mapped (by
    intro S hs T ht cmp
    obtain ⟨a,b,pos,X,rfl⟩ := form S hs
    obtain ⟨U,hu,rfl⟩ := List.mem_map.mp ht
    exact (after U hu).split pos ((NativeBranches.exact ..).mpr cmp))
  refine ⟨_,post,by rw [List.length_append,List.length_map]; unfold count; omega,?_⟩
  intro T ht
  rcases List.mem_append.mp ht with h|h
  · obtain ⟨a,b,pos,X,rfl⟩ := form T h
    exact ⟨slot.mark pos,fun P hp cmp => avoidSixSplit hp ((NativeBranches.exact ..).mpr cmp)⟩
  obtain ⟨U,hu,rfl⟩ := List.mem_map.mp h
  exact ⟨(after U hu).mark,fun P hp cmp => (after U hu).six hp ((NativeBranches.exact ..).mpr cmp)⟩

theorem colour : count + 1 ≤ W := by
  obtain ⟨xs,ok,len,safe⟩ := tail
  have full := DecimalExchange.join sixLegal
    (show TreeLegal (2+(firstSix.map real).length) xs from ok) (by
      intro S hs T ht
      obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hs
      exact (safe T ht).2 _ hP)
  have cap := (peakSpec 2 hasB).2 _ full (by
    intro T ht
    rcases List.mem_append.mp ht with h|h
    · obtain ⟨P,hP,rfl⟩ := List.mem_map.mp h
      exact GoucherPre.containsB (sixMem hP)
    exact (safe T h).1)
  have six : (firstSix.map real).length = 6 := rfl
  rw [List.length_append,six] at cap
  unfold W
  omega

theorem lower : count + weak count ≤ TREE 3 := by
  rw [FriedmanOrderBridge.TREE_eq_native]
  have cap := protect (fun _ => True)
  have col := colour
  have tail := FundingTail.peakMono (fun _ : Tree 1 => True) col
  unfold weak
  omega

theorem distance :
    prior * 2^prior < iterate Spine.twos prior prior ∧
    iterate Spine.twos prior prior ≤ iterate (Band.op prior weak) prior prior ∧
    iterate (Band.op prior weak) prior prior ≤ Guard.wave 0 prior ∧
    Guard.wave 0 prior ≤ FanGuard.power FanGuard.depth prior ∧
    FanGuard.power FanGuard.depth prior ≤ power 0 prior ∧
    power 0 prior ≤ power (depth-1) prior ∧
    power (depth-1) prior ≤ result ∧
    result < count ∧ count < count + weak count ∧ count + weak count ≤ TREE 3 := by
  obtain ⟨d,a,b⟩ := sizes
  have two : 2 ≤ prior := by omega
  have more := weakGrow result
  have endgame := weakGrow count
  exact ⟨Spine.doubling (by omega),Band.towersLe (by omega) (by omega) _,
    AfterBand.repeated prior prior two,FanGuard.level (Nat.zero_le _) two,
    FanGuard.level b two,level (Nat.zero_le _) two,level (Nat.sub_le _ _) two,
    by unfold count length; omega,by omega,lower⟩

theorem comparison :
    FanGuard.count + weak FanGuard.count < count + weak count ∧ count + weak count ≤ TREE 3 := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := distance
  have le : prior ≤ prior * 2^prior := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  change prior < _ ∧ _
  exact ⟨by omega,j⟩

#print axioms distance
#print axioms comparison
#print axioms tail
#print axioms colour
#print axioms lower
end TreeThree.HighFan
