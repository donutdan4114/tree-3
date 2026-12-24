import TreeThree.EightFund
import TreeThree.PureJump

/-! Turn a loss in the blue-containing block into a quantitative
comparison of entire unrestricted continuations. -/
namespace TreeThree.EightLoss
open TreeResearch GlobalExchange
open Small (Bi hit)
open CapIter (diagonal)
open CapHeight (rounds)
open MarkerGrowth (iterate)
open PureJump (total)
open EightCover (Candidate)
open Eight (Full)
open EightClocks (value ready opening remaining left right)
open OpeningLift (anyTree)

set_option exponentiation.threshold 1200

variable {p Y : Bi} {w : FundingShapes.Bi} {u : Candidate}

theorem factor (r : Shift.Order p Y w) (hu : Full u) :
    8 + value anyTree p Y w u = total (9 + value hit p Y w u) := by
  have big : 128 ≤ 9 + value hit p Y w u :=
    (by decide : 128 ≤ 2^999).trans (EightFund.capital r u)
  unfold value at big
  rw [←remaining] at big
  have a : OpeningHC.D.1 ∈ opening p Y w u :=
    List.mem_append_left _ (List.mem_append_left _ (.head _))
  have h := ShiftPhase.separate (ready r hu) a big
  rw [remaining,remaining] at h
  unfold total value
  rw [h]
  omega

private theorem mono : Monotone total := by
  intro a b h
  exact Nat.sub_le_sub_right (Nat.add_le_add h (FundingTail.peakMono _ h)) _

private theorem repeated {d : Nat}
    (one : ∀ {s}, 2^999 ≤ s → iterate diagonal d (total s) < total (s+1))
    {s t k : Nat} (big : 2^999 ≤ s) (pos : 0 < k) (h : s+k ≤ t) :
    iterate diagonal (d*k) (total s) < total t := by
  apply lt_of_lt_of_le _ (mono h)
  cases k with
  | zero => contradiction
  | succ k =>
    clear h pos
    induction k with
    | zero => rw [Nat.mul_one]; exact one big
    | succ k ih =>
      rw [Nat.mul_succ d (k+1),SafeGrowth.plus,←Nat.add_assoc]
      exact (SafeGrowth.iterMono (g:=diagonal) (fun a => CapIter.diagonalMono a) d ih.le).trans_lt
        (one (big.trans (Nat.le_add_right _ _)))

theorem amplify {s t k : Nat} (big : 2^999 ≤ s) (pos : 0 < k) (h : s+k ≤ t) :
    iterate diagonal (rounds*k) (total s) < total t :=
  repeated (d:=rounds) (fun m => PureJump.jump m) big pos h

def loss (u : Candidate) : Nat := if u = .ggg ∨ u = .b_gg then 1 else 4

theorem margin (r : Shift.Order p Y w) (hu : Full u) (ne : u ≠ .bgg) :
    iterate diagonal (rounds * loss u) (8 + value anyTree p Y w u) <
      8 + value anyTree p Y w .bgg := by
  rw [factor r hu,factor r EightClocks.full]
  have h : loss u + value hit p Y w u ≤ value hit p Y w .bgg := EightFinal.margin r hu ne
  exact amplify (EightFund.capital r u) (by unfold loss; split <;> decide) (by omega)

private theorem compare {d a b : Nat}
    (one : ∀ {s}, 2^999 ≤ s → iterate diagonal d (total s) < total (s+1))
    (ha : 2^999 ≤ a) (hb : 2^999 ≤ b) :
    total a = total b ∨ iterate diagonal d (total a) < total b ∨
      iterate diagonal d (total b) < total a := by
  rcases lt_trichotomy a b with h|h|h
  · exact .inr (.inl ((one ha).trans_le (mono h)))
  · exact .inl (congrArg total h)
  exact .inr (.inr ((one hb).trans_le (mono h)))

/-- Distinct continuation lengths in the two surviving rows cannot
be close. A tie is still possible. -/
theorem separation :
    let a := 8 + left anyTree
    let b := 8 + right anyTree
    a = b ∨ iterate diagonal rounds a < b ∨ iterate diagonal rounds b < a := by
  dsimp only [left,right]
  rw [factor EightClocks.chains EightClocks.full,factor EightClocks.stars EightClocks.full]
  exact compare (d:=rounds) (fun h => PureJump.jump h)
    (EightFund.capital EightClocks.chains _) (EightFund.capital EightClocks.stars _)

#print axioms factor
#print axioms amplify
#print axioms margin
#print axioms separation
end TreeThree.EightLoss
