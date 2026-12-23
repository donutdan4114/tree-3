import TreeThree.OpeningHC
import TreeThree.OpeningBD
import TreeThree.OpeningIB
import TreeThree.OpeningStar
import TreeThree.OpeningChain

/-! Five pairs suffice simultaneously for the colour, binary, comb,
height and full games. The simplification of the first one is enough
to find a common optimizer, without recolouring pure one trees. -/
namespace TreeThree.OpeningFive
open TreeResearch GlobalExchange Small Pairs Opening OpeningMark OpeningLift
open OpeningHC (ten D E₀ F G I J K)
open MultiOrder (W)
open FriedmanOrderBridge (TREE)

def five : List Pair := [A,D,E₀,F,G]

theorem sub {p : Pair} (hp : p ∈ five) : p ∈ raw := by
  apply OpeningHC.sub
  simp only [five,List.mem_cons,List.not_mem_nil,or_false] at hp
  simp only [ten,List.mem_cons]
  tauto

theorem drops :
    2 + score hit B ≤ score hit D ∧ 4 + score hit C ≤ score hit D ∧
    5 + score hit I ≤ score hit D ∧ score hit J ≤ score hit E₀ ∧ score hit K ≤ score hit E₀ := by
  have b : 2 + score hit B ≤ score hit D := OpeningBD.transfer
  have c := OpeningCB.transfer
  have i : 3 + score hit I ≤ score hit B := OpeningIB.transfer
  exact ⟨b,by omega,by omega,OpeningStar.transfer,OpeningChain.chainToStar⟩

theorem covers (p : Pair) (hp : p ∈ ten) : ∃ q ∈ five, score hit p ≤ score hit q := by
  obtain ⟨b,c,i,j,k⟩ := drops
  have d : D ∈ five := by simp [five]
  have e : E₀ ∈ five := by simp [five]
  simp only [ten,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h|h|h <;> subst p
  · exact ⟨A,by simp [five],Nat.le_refl _⟩
  · exact ⟨D,d,by omega⟩
  · exact ⟨D,d,by omega⟩
  · exact ⟨D,d,Nat.le_refl _⟩
  · exact ⟨E₀,e,j⟩
  · exact ⟨E₀,e,Nat.le_refl _⟩
  · exact ⟨F,by simp [five],Nat.le_refl _⟩
  · exact ⟨E₀,e,k⟩
  · exact ⟨G,by simp [five],Nat.le_refl _⟩
  · exact ⟨D,d,by omega⟩

theorem colour : W 0 = 4 + best hit five := by
  have lo := dominates covers
  have hi : best hit five ≤ best hit raw :=
    dominates (fun p hp => ⟨p,sub hp,Nat.le_refl _⟩)
  have a := OpeningHC.colour
  have b := Opening.colour
  omega

theorem joint :
    ∃ p ∈ five, W 0 = 4 + score hit p ∧ BinarySplit.v 0 = 4 + score (wide 0) p ∧
      TREEn.u 0 = 4 + score (Front.allow 0) p ∧
      TREEn.w 0 = 4 + score (Collapse.external 0) p ∧
      TREE 3 = 3 + score anyTree p :=
  OpeningLift.joint (fun _ m => sub m) colour

/-- Whenever a collection suffices for the first colour stage, the same
collection suffices for the full length and for the input to the endgame. -/
theorem scores {bs : List Pair} (inside : ∀ p ∈ bs, p ∈ raw)
    (opt : W 0 = 4 + best hit bs) :
    TREE 3 = 3 + best anyTree bs ∧ TREEn.u 0 = 4 + best (Front.allow 0) bs := by
  obtain ⟨p,hp,_,_,u,_,v⟩ := OpeningLift.joint inside opt
  have first : 3 + best anyTree bs ≤ TREE 3 := by
    have ep : TREE 3 = 1 + peak 2 anyTree := by
      rw [FriedmanOrderBridge.TREE_eq_native]
      exact OpeningEquivalence.exactOpening 2
    have room : 3 ≤ TREE 3 := by omega
    have h : best anyTree bs ≤ TREE 3 - 3 := by
      apply all_le
      intro q hq
      have := OpeningLift.cap (A:=anyTree) (inside q hq) (fun _ _ => trivial)
      omega
    omega
  have second : 4 + best (Front.allow 0) bs ≤ TREEn.u 0 := by
    have h : best (Front.allow 0) bs ≤ TREEn.u 0 - 4 := by
      apply all_le
      intro q hq
      have cap := OpeningLift.cap (A:=Front.allow 0) (inside q hq) (fun _ h a => h a.1)
      rw [←Front.reduction] at cap
      omega
    omega
  have a := member (A:=anyTree) hp
  have b := member (A:=Front.allow 0) hp
  omega

theorem exactFive :
    TREE 3 = 3 + best anyTree five ∧ TREEn.u 0 = 4 + best (Front.allow 0) five :=
  scores (fun _ h => sub h) colour

#print axioms drops
#print axioms joint
#print axioms exactFive
end TreeThree.OpeningFive
