import TreeThree.SafeCompare
import TreeThree.SafeSeed

/-! A numerical lower estimate from the same pair of constructions
after either surviving fourth move. -/
namespace TreeThree.SafeBound
open TreeResearch GlobalExchange GoucherRuns SafeGrowth
open DGoal (Safe F L)
open MarkerGrowth (iterate)
open FriedmanOrderBridge (TREE)

noncomputable def base := HighFan.count - 7
/-- Keep huge iteration counts symbolic during conversion. -/
noncomputable def hold (n : Nat) : Nat := Classical.choose (show ∃ m, m=n from ⟨n,rfl⟩)
theorem held (n : Nat) : hold n = n :=
  Classical.choose_spec (show ∃ m, m=n from ⟨n,rfl⟩)

noncomputable def rounds := hold 452101820
noncomputable def value (k : Nat) := iterate (jump base) k base
noncomputable def count := 8589934593 + value rounds
noncomputable def prior := HighFan.count + weak HighFan.count

theorem large : 20 ≤ base := SafeSeed.large

theorem play {k t : Nat} (room : 8+19*k ≤ t) : value k ≤ peak t Safe :=
  (jumps large SafeSeed.seed (start SafeSeed.seed) k).trans (FundingTail.peakMono _ room)

theorem both : count+1 ≤ 5 + min (DFour.residual F) (DFour.residual L) := by
  have a := play (k:=rounds) (t:=8589934594) (by rw [rounds,held]; decide)
  have add {x y z : Nat} (h : x ≤ y) (k : 8589934589 + y ≤ z) :
      8589934593 + x + 1 ≤ 5 + z := by omega
  exact add a T5.both

theorem clock {k : Nat} (h : k+1 ≤ 5 + min (DFour.residual F) (DFour.residual L)) :
    k+1 ≤ FundingTail.W := by
  have hW : k+1 ≤ MultiOrder.W 0 := by rw [DTwo.colour]; omega
  change k+1 ≤ 2+peak 2 Small.hit at hW
  obtain ⟨xs,ok,a,len⟩ := (peakSpec 2 Small.hit).1
  have hi := (peakSpec 2 FundingTail.hasB).2 xs ok (fun T m => OpeningMark.zeroExists (a T m))
  unfold FundingTail.W
  omega

theorem finish {k : Nat} (h : k+1 ≤ FundingTail.W) : k + weak k ≤ TREE 3 := by
  rw [FriedmanOrderBridge.TREE_eq_native]
  have cap := FundingTail.protect (fun _ => True)
  have tail := FundingTail.peakMono (fun _ : Tree 1 => True) h
  unfold weak
  omega

theorem colour : count+1 ≤ FundingTail.W := clock (k:=count) both

theorem lower : count + weak count ≤ TREE 3 := finish (k:=count) colour

theorem compareFirst : prior < iterate gain 9 base := by
  have l := large
  have eq : HighFan.count = base+7 := by unfold base at *; omega
  have aux (n x : Nat) (h : 20 ≤ n) (k : x = n+7) :
      x + weak x < iterate gain 9 n := by
    have a := iterGrow gain rise 7 n
    have b := gainWeak x (by omega)
    have c := gainMono (show x ≤ iterate gain 7 n by omega)
    have d : weak x ≤ iterate gain 8 n := by rw [last gain 7]; exact b.trans c
    have e := weakGrow x
    have f := funds (show 20 ≤ iterate gain 8 n by omega)
    have r : iterate gain 9 n = gain (iterate gain 8 n) := last _ 8 _
    omega
  exact aux _ _ l eq

theorem growth :
    prior < iterate gain 9 base ∧ iterate gain 9 base ≤ iterate gain (hold times) base ∧
    iterate gain (hold times) base < value rounds ∧ value rounds < count ∧
    count < count + weak count ∧ count + weak count ≤ TREE 3 := by
  have h := large
  exact ⟨compareFirst,iterSteps rise (by rw [held]; decide),
    jumpLt h (by omega) (by rw [held,rounds,held]; decide : hold times < 18*rounds),Nat.lt_add_of_pos_left (by decide : 0 < 8589934593),
    Nat.lt_add_of_pos_right ((Nat.zero_le count).trans_lt (weakGrow count)),lower⟩

theorem comparison : prior < count + weak count ∧ count + weak count ≤ TREE 3 := by
  obtain ⟨a,b,c,d,e,f⟩ := growth
  exact ⟨((((a.trans_le b).trans c).trans d).trans e),f⟩

#print axioms play
#print axioms both
#print axioms colour
#print axioms lower
#print axioms growth
#print axioms comparison
end TreeThree.SafeBound
