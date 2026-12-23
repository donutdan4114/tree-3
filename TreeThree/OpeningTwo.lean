import TreeThree.OpeningFive
import TreeThree.OpeningGroup
import TreeThree.OpeningAD

/-! Two explicit openings suffice simultaneously. We do not assert
that all optimizers must start with one of these pairs. -/
namespace TreeThree.OpeningTwo
open TreeResearch GlobalExchange Small Pairs Opening OpeningMark OpeningLift
open OpeningHC (D E₀ F G)
open MultiOrder (W)
open FriedmanOrderBridge (TREE)

def two : List Pair := [D,E₀]

theorem sub {p : Pair} (hp : p ∈ two) : p ∈ raw := by
  apply OpeningFive.sub
  simp only [two,List.mem_cons,List.not_mem_nil,or_false] at hp
  simp only [OpeningFive.five,List.mem_cons]
  tauto

theorem gaps : 23 + 3 * score hit A ≤ score hit D ∧
    9 + score hit F ≤ score hit D ∧ 9 + score hit G ≤ score hit D := by
  have c := OpeningFive.drops.2.1
  have f : 5 + score hit F ≤ score hit C := OpeningGroup.fToC
  have g : 5 + score hit G ≤ score hit C := OpeningGroup.gToC
  exact ⟨OpeningAD.transfer, by omega, by omega⟩

theorem covers (p : Pair) (hp : p ∈ OpeningFive.five) :
    ∃ q ∈ two, score hit p ≤ score hit q := by
  obtain ⟨a,f,g⟩ := gaps
  have d : D ∈ two := by simp [two]
  simp only [OpeningFive.five,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with h|h|h|h|h <;> subst p
  · exact ⟨D,d,by omega⟩
  · exact ⟨D,d,Nat.le_refl _⟩
  · exact ⟨E₀,by simp [two],Nat.le_refl _⟩
  · exact ⟨D,d,by omega⟩
  · exact ⟨D,d,by omega⟩

theorem colour : W 0 = 4 + best hit two := by
  have lo := dominates covers
  have hi : best hit two ≤ best hit raw :=
    dominates (fun p hp => ⟨p,sub hp,Nat.le_refl _⟩)
  have a := OpeningFive.colour
  have b := Opening.colour
  omega

theorem joint :
    ∃ p ∈ two, W 0 = 4 + score hit p ∧ BinarySplit.v 0 = 4 + score (wide 0) p ∧
      TREEn.u 0 = 4 + score (Front.allow 0) p ∧
      TREEn.w 0 = 4 + score (Collapse.external 0) p ∧
      TREE 3 = 3 + score anyTree p :=
  OpeningLift.joint (fun _ m => sub m) colour

theorem exactTwo :
    TREE 3 = 3 + max (score anyTree D) (score anyTree E₀) ∧
    TREEn.u 0 = 4 + max (score (Front.allow 0) D) (score (Front.allow 0) E₀) := by
  simpa [best,two] using OpeningFive.scores (fun _ h => sub h) colour

theorem wPair : W 0 = 4 + max (score hit D) (score hit E₀) := by
  simpa [best,two] using colour

theorem ifD (h : score hit E₀ ≤ score hit D) :
    TREE 3 = 3 + score anyTree D ∧ TREEn.u 0 = 4 + score (Front.allow 0) D := by
  have opt := wPair
  rw [max_eq_left h] at opt
  have m : D ∈ raw := sub (by simp [two])
  exact ⟨atTree m opt, atFront m opt⟩

#print axioms gaps
#print axioms joint
#print axioms exactTwo
#print axioms ifD
end TreeThree.OpeningTwo
