import TreeThree.StarWarm
import TreeThree.MixCode
import TreeThree.FullSize

/-! A single unary parent separates the coded avoiders from the
complete tag. Every child of that tag is smaller than the code. -/
noncomputable section
namespace TreeThree.StarHigh
open TreeResearch
open ProfileTrees (E)
open RayShape (bush node up project upIn upSize)
open FullCode (full fullSize fullDegree)
variable {d i k n t : Nat} {T U V B : Tree 1}

theorem skipFull (hd : 2 ≤ d) (hi : 1 ≤ i) (e : E (full d i) (up T)) :
    E (full d i) T := by
  cases i with
  | zero => omega
  | succ i =>
    rw [full] at e ⊢
    exact SecondLift.branchDive hd e

theorem above (hi : 1 ≤ i) (big : (full d (i-1)).n < T.n) :
    ¬ E (up T) (full d i) := by
  cases i with
  | zero => omega
  | succ i =>
    rw [full]
    intro e
    rcases project e with ⟨_,_,s⟩|⟨_,s⟩
    · exact (not_le_of_gt big) (ProfileTrees.mono (s 0))
    exact (not_le_of_gt big) (ProfileTrees.mono (ProfileTrees.law.trans (upIn _) s))

theorem fullBig (hd : 2 ≤ d) (hi : 1 ≤ i) : 3 ≤ (full d i).n := by
  cases i with
  | zero => omega
  | succ i =>
    rw [fullSize]
    have := Nat.le_mul_of_pos_right d (full d i).nonempty
    omega

def fee (d i : Nat) := d * (full d (2*i)).n + 4

theorem make (hd : 3 ≤ d) (hi : 1 ≤ i) (small : E B (full d i)) :
    ∃ c, MixCode.Kit (bush (d+1)) B (full d (2*i)) c (fee d i) ∧
      ∀ T, ¬ E B T → ¬ E (bush (d+1)) (c T) := by
  have pos : 1 ≤ 2*i := by omega
  have big : 3 ≤ (full d (2*i)).n := fullBig (by omega) pos
  have miss := fullDegree d (2*i)
  obtain ⟨c,spec,back⟩ := FullCode.compileStrict (i:=i) hd
  have bad (T) (h : ¬ E B T) : ¬ E (full d i) T :=
    fun e => h (ProfileTrees.law.trans small e)
  have low (T) (h : ¬ E B T) : ¬ E (bush (d+1)) (up (c T)) :=
    fun e => (spec T (bad T h)).2.2.1 (SecondLift.branchDive (by omega) e)
  refine ⟨fun T => up (c T),⟨?_,⟨big,fun V e => miss
      (ProfileTrees.law.trans (GuardPair.left _ _) e)⟩,
    ?_,fun U V u v e => back U V (bad U u) (bad V v) (SecondLift.upCancel e)⟩,low⟩
  · exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by omega : 0 < d)) _
  intro T h
  obtain ⟨_,nq,_,large,budget⟩ := spec T (bad T h)
  refine ⟨?_,?_,fun V e => low T h (ProfileTrees.law.trans (GuardPair.left _ _) e),
    fun e => nq (skipFull (by omega) pos e),above pos large⟩
  · have := (full d (2*i-1)).nonempty
    rw [upSize]
    omega
  rw [upSize,Nat.add_comm]
  exact budget.trans ((Nat.mul_le_mul_right T.n (show d * (full d (2*i)).n + 2 ≤ fee d i by
    unfold fee; omega)).trans (Nat.le_add_right _ _))

#print axioms make
end TreeThree.StarHigh
end
