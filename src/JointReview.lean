import ReviewCodex
import ReviewClaude
import TREEnDigits
import FiniteInspection

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace JointReview
open StandardTree CombReplay GlobalExchange TreeResearch

private theorem clock_le {q : Nat} (a b : Fin q) : FiniteCut.W a ≤ FiniteCut.W b := by
  obtain ⟨⟨xs,h,allowed,len⟩,_⟩ := peakSpec 2 (fun T : Tree q => ¬FiniteCut.Pure a T)
  have bound := (peakSpec 2 (fun T : Tree q => ¬FiniteCut.Pure b T)).2 _
    (MultiOrder.paintLegal a b h) (by
      intro S mem pureS
      obtain ⟨T,ht,rfl⟩ := List.mem_map.mp mem
      apply allowed T ht
      apply (MultiOrder.paintOnly a b a T).mp
      rwa [MultiOrder.swapFirst])
  rw [List.length_map,len] at bound
  unfold FiniteCut.W
  omega

theorem clocks {r : Nat} (c : Fin (r+2)) : FiniteCut.W c = MultiOrder.W r :=
  Nat.le_antisymm (clock_le c (MultiOrder.designated r)) (clock_le (MultiOrder.designated r) c)

theorem colourRemoval (r : Nat) (c : Fin (r+2)) :
    FriedmanOrderBridge.TREE (r+3)+1 =
      FiniteCut.W c + peak (FiniteCut.W c) (fun _ : Tree 1 => True) := by
  rw [FriedmanOrderBridge.TREE_eq_native, clocks]
  exact MultiGlobal.global r

theorem heightAgreement (r : Nat) : AllTreeArithmetic.height (r+3)=TREEn.w r := by
  obtain ⟨lo,a⟩ := AllTreeArithmetic.height_spec (r+3) (by omega)
  obtain ⟨lo',b⟩ := TREEn.identity r
  unfold TowerResidues.last at b
  have grow := TowerResidues.grow 250
  have ga := TowerResidues.grow (AllTreeArithmetic.height (r+3)-3)
  have gb := TowerResidues.grow (TREEn.w r-3)
  rcases Nat.lt_trichotomy (AllTreeArithmetic.height (r+3)-3) (TREEn.w r-3) with less|same|greater
  · have := TREEnDigits.towerStrict less; omega
  · omega
  · have := TREEnDigits.towerStrict greater; omega

theorem heightFund (n : Nat) (hn : 3≤n) : tower 250+3 ≤ AllTreeArithmetic.height n := by
  obtain ⟨r,rfl⟩ : ∃r,n=r+3 := ⟨n-3,by omega⟩
  rw [heightAgreement]; exact TREEn.funded r

theorem strict {n m : Nat} (h : n<m) : FriedmanOrderBridge.TREE n < FriedmanOrderBridge.TREE m := by
  simpa only [FriedmanOrderBridge.TREE_eq_native] using TREEnDigits.strict h

theorem common (n m k : Nat) (hn : 3≤n) (hlt : n<m) :
    (FriedmanOrderBridge.TREE n % 10^k = FriedmanOrderBridge.TREE m % 10^k) ↔
    k+4 ≤ AllTreeArithmetic.height n := by
  obtain ⟨r,rfl⟩ : ∃r,n=r+3 := ⟨n-3,by omega⟩
  obtain ⟨s,rfl⟩ : ∃s,m=s+3 := ⟨m-3,by omega⟩
  rw [heightAgreement, FriedmanOrderBridge.TREE_eq_native, FriedmanOrderBridge.TREE_eq_native]
  exact TREEnDigits.commonDigits r s (by omega) k

/-- The first failing precision is tested explicitly across TREE(3), TREE(4). -/
theorem boundary : let w := OuterAbsorption.w
    (StandardTree.TREE 3 % 10^(w-4) = StandardTree.TREE 4 % 10^(w-4)) ∧
    (StandardTree.TREE 3 % 10^(w-3) ≠ StandardTree.TREE 4 % 10^(w-3)) := by
  dsimp only
  have lo := TREEn.funded 0
  rw [TREEnDigits.sameHeight] at lo
  have := TowerResidues.grow 250
  constructor
  · apply (TREEnDigits.threeFour _).mpr; rw [TREEnDigits.sameHeight]; omega
  · intro eq; have h := (TREEnDigits.threeFour _).mp eq
    rw [TREEnDigits.sameHeight] at h; omega

/-- The smallest-height pair realizes the boundary for the entire family. -/
theorem allCommon (k : Nat) :
    (∀ n : Nat, 3 ≤ n → StandardTree.TREE 3 % 10^k = StandardTree.TREE n % 10^k) ↔
    k+4 ≤ OuterAbsorption.w := by
  rw [←TREEnDigits.sameHeight]
  constructor
  · intro h; exact (TREEnDigits.threeFour k).mp (h 4 (by decide))
  · intro h n hn
    obtain ⟨s,rfl⟩ : ∃s, n=s+3 := ⟨n-3,by omega⟩
    cases s with
    | zero => rfl
    | succ s => exact (TREEnDigits.commonDigits 0 (s+1) (by omega) k).mpr h

/-- Strict increase gives one extra guaranteed place per additional colour
when the comparison starts at that colour count. -/
theorem heightSpacing (r : Nat) : OuterAbsorption.w + r ≤ TREEn.w r := by
  rw [←TREEnDigits.sameHeight]
  induction r with
  | zero => simp
  | succ r ih =>
    exact Nat.lt_of_le_of_lt ih (TREEnDigits.heightStrict (Nat.lt_succ_self r))

#print axioms allCommon
#print axioms heightSpacing
#print axioms colourRemoval
#print axioms heightAgreement
#print axioms heightFund
#print axioms strict
#print axioms common
#print axioms boundary
end JointReview
