import TreeThree.EThree
import TreeThree.ELOne
import TreeThree.EKOne
import TreeThree.EKTwo
import TreeThree.SingleCeiling

/-! The opening 00 followed by 0(1,1) can be used in a longest play.
We prove a strict gap in the colour game. In the full game we claim
existence of an optimizer, with no uniqueness condition. -/
namespace TreeThree.OpeningOne
open TreeResearch GlobalExchange Small Pairs Opening OpeningLift
open OpeningHC (D E₀)
open OpeningFour (residual menu)
open MultiOrder (W)
open FriedmanOrderBridge (TREE)

theorem lastThree {p : Bi} (h : p ∈ EThree.threeLeft) :
    361 + 61 * residual p ≤ score hit D := by
  simp only [EThree.threeLeft,OpeningFour.groupK,List.mem_append,List.mem_cons,List.not_mem_nil,
    or_false] at h
  rcases h with (rfl|rfl)|rfl
  · exact EKOne.bound
  · exact EKTwo.bound
  exact ELOne.transfer

theorem all {p : Bi} (h : p ∈ menu) : 9 + 3 * residual p ≤ score hit D := by
  rcases ESix.partition.mp h with c|s
  · exact ESix.discard c
  rcases EThree.partition.mp s with j|k
  · have := EThree.discard j
    omega
  have := lastThree k
  omega

theorem gap : 6 + 3 * score hit E₀ ≤ score hit D := by
  have low := EKTwo.bound
  have a : score hit E₀ ≤ (score hit D - 6) / 3 := by
    apply (OpeningFour.split _).mpr
    intro p m
    have := all m
    omega
  omega

theorem strict : score hit E₀ < score hit D := by
  have := gap
  omega

theorem colour : W 0 = 4 + score hit D := by
  rw [OpeningTwo.wPair,max_eq_left strict.le]

theorem member : D ∈ raw := OpeningTwo.sub (by simp [OpeningTwo.two])

theorem tree : TREE 3 = 3 + score anyTree D := atTree member colour

theorem joint :
    W 0 = 4 + score hit D ∧ BinarySplit.v 0 = 4 + score (wide 0) D ∧
    TREEn.u 0 = 4 + score (Front.allow 0) D ∧
    TREEn.w 0 = 4 + score (Collapse.external 0) D ∧
    TREE 3 = 3 + score anyTree D :=
  ⟨colour,atWide member colour,atFront member colour,atHeight member colour,tree⟩

theorem upper : TREE 3 ≤ SingleCeiling.limit := SingleCeiling.upper tree

theorem interval :
    Bracket.low ≤ TREEn.u 0 ∧ TREEn.u 0 ≤ SingleCeiling.high ∧
    SingleCeiling.high ≤ Trim.high := SingleCeiling.interval tree

theorem bounds :
    Bracket.score Bracket.low ≤ TREE 3 ∧ TREE 3 ≤ Bracket.score SingleCeiling.high ∧
    Bracket.score SingleCeiling.high ≤ Bracket.score Trim.high ∧
    Bracket.score SingleCeiling.high ≤ SingleCeiling.limit ∧
    SingleCeiling.limit ≤ Trim.limit := SingleCeiling.bounds tree

theorem packed : TREE 3 = Packed.value (Bracket.score SingleCeiling.high) :=
  SingleCeiling.packed tree

#print axioms all
#print axioms gap
#print axioms joint
#print axioms bounds
#print axioms packed
end TreeThree.OpeningOne
