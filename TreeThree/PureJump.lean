import TreeThree.CapFinal

/-! One more vertex in the initial budget of a long one-colour
game pays for many successive iterations of the diagonal function. -/
namespace TreeThree.PureJump
open TreeResearch GlobalExchange
open Bracket (score)
open CapIter (diagonal)
open LowFork (finish)
open MarkerGrowth (iterate)
open CombReplay (tower)

set_option exponentiation.threshold 1200

noncomputable def total (s : Nat) := s + peak s (fun _ : Tree 1 => True) - 1

private theorem first {n b : Nat} (big : 20 ≤ n) (room : n+5 ≤ b) :
    diagonal n < score b := by
  let a := (n+2)/2
  have fit : 10 ≤ a := by unfold a; omega
  have hi := ClockMath.closeLarge a
  rw [←ExtraCap.scoreClose (by omega)] at hi
  have cover : n ≤ score a := by unfold a at *; omega
  have mono {x y : Nat} (le : x ≤ y) : tower x ≤ tower y := by
    rcases Nat.eq_or_lt_of_le le with rfl|h
    · exact le_rfl
    exact (TREEnDigits.towerStrict h).le
  exact (SafeGrowth.iterMono mono n cover).trans_lt
    (ScoreGrowth.many fit (by unfold a; omega))

private theorem base {s : Nat} (big : 2^999 ≤ s) :
    total s + 5 ≤ finish (Ternary.finish s + 4) := by
  have pos := (by decide : 1 ≤ 2^999).trans big
  have bound := LowFork.lift (Ternary.finish s)
  unfold total
  rw [BinarySplit.unrestricted s big]
  unfold finish Ternary.finish at *
  omega

/-- Four more vertices in the binary phase pay for each further
diagonal iteration. -/
theorem stages {s k : Nat} (big : 2^999 ≤ s) (positive : 0 < k) :
    iterate diagonal k (total s) < score (finish (Ternary.finish s + 4*k)) := by
  have large := (by decide : 21 ≤ 2^999).trans big
  have start : 21 ≤ Ternary.finish s := large.trans (Nat.le_add_right _ _)
  cases k with
  | zero => contradiction
  | succ k =>
    clear positive
    induction k with
    | zero => exact first (by unfold total; omega) (base big)
    | succ k ih =>
      have fit : 10 ≤ finish (Ternary.finish s + 4*(k+1)) := by unfold finish; omega
      have room := CapPeel.step (by omega : 6 ≤ finish (Ternary.finish s + 4*(k+1)))
      rw [SafeGrowth.last,Nat.mul_succ 4 (k+1),←Nat.add_assoc]
      exact ((CapIter.diagonalMono ih.le).trans_lt (CapIter.jump fit)).trans_le
        (Bracket.mono ((Nat.add_le_add_left (by decide : 1 ≤ 5) _).trans room))

theorem jump {s : Nat} (big : 2^999 ≤ s) :
    iterate diagonal CapHeight.rounds (total s) < total (s+1) := by
  have large := (by decide : 13 ≤ 2^999).trans big
  have room := HighInsert.extraHigh large
  rw [CapHeight.eight] at room
  have step := stages big (Nat.lt_of_lt_of_le (by decide : 0 < 2) CapFinal.large)
  have le : finish (Ternary.finish s + 4*CapHeight.rounds) ≤ finish (Ternary.finish (s+1)) :=
    Nat.add_le_add room (FundingTail.peakMono _ room)
  refine step.trans_le ((Bracket.mono le).trans ?_)
  have fit : 6 ≤ finish (Ternary.finish (s+1)) := by unfold finish Ternary.finish; omega
  have reach : Cascade.close (finish (Ternary.finish (s+1))) ≤
      s+1 + peak (s+1) (fun _ : Tree 1 => True) := Ternary.onward _
  rw [←ExtraCap.scoreClose fit] at reach
  exact Nat.le_sub_of_add_le reach

#print axioms stages
#print axioms jump
end TreeThree.PureJump
