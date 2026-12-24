import TreeThree.MiddleRows
import TreeThree.MiddleTrim

/-! A strict-upper witness pays before twice the initial allowance.
Beyond it the two sorted stems pay from the pruned interval. -/
noncomputable section
namespace TreeThree.MiddleCut
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (bush bushSize up upIn upSize)
open StarWarm (B J leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open TrioMore (Three)
open TrioNext (Opt Live)
open MixOrder (Both)
open MarkedCut (Product top mid Later)
variable {k s r : Nat} {C D W T V : Tree 1} {x y z p : Trio}
  {pre xs ys ws : List Trio}
open ArmReplay (stem stemSize stemIn)
open MiddlePacket (R Rsize Rmid stemMid)

theorem fee (eq : k = leaves-1) (pos : 1 ≤ s) :
    (k+1)*(s+1)+4*s ≤ 2^50*s := by
  have m := Nat.mul_le_mul_right (s+1) (show k+1 ≤ 2^48 by subst k; decide)
  omega

theorem early {t n : Nat} (one : 1 ≤ t) (large : 2^(1000*t) ≤ n)
    (small : s ≤ 2*t) :
    2^50*s ≤ n ∧ s < n := by
  have z : 1000*t ≤ 2^(1000*t) := Nat.lt_two_pow_self.le
  have a := Nat.mul_le_mul_left (2^52) (Nat.lt_two_pow_self (n:=t)).le
  rw [←Nat.pow_add] at a
  have l := a.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 52+t ≤ 1000*t by omega))
  omega

theorem payRows (eq : k = leaves-1) (large : 2*Trio.initial ≤ s)
    (len : r+(3*k+9) = s) (size : cost ![B k,C,D] ≤ s) (le : C.n ≤ D.n)
    (c : mid k C) :
    ∃ ws, Play (s+r) ws ∧ 2^50*s ≤ ws.length ∧
      ∀ p ∈ ws, Pairs k p ∧ ∃ P Q, p = ![B k,P,Q] ∧ E (R k C) P ∧ E (R k C) Q ∧
        (R k C).n < P.n ∧ (R k C).n < Q.n := by
  have hk : 500 ≤ k := by subst k; decide
  have ht : Trio.initial = 3*k+8 := by subst k; decide
  have b : 6 ≤ k := by omega
  let l := s-5*k-27
  have lo : s ≤ 8*(l-105) := by unfold l; omega
  have lim : 110 ≤ l+2 := by omega
  obtain ⟨us,⟨h,_⟩,n⟩ := Sorted.rowsLower 55 l lim
  have fit : 2*C.n+3*k+21+l ≤ s+r := by
    rw [cost3,bSize] at size
    unfold l
    omega
  refine ⟨_,fillerPlay b c h fit,?_,?_⟩
  · rw [List.length_map]
    unfold Sorted.P at n
    have a : l ≤ s := by unfold l; omega
    omega
  intro p m
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
  exact ⟨fillerPairs b c u,_,_,rfl,stemIn _ _,stemIn _ _,
    by rw [stemSize]; omega,by rw [stemSize]; omega⟩

#print axioms fee
#print axioms early
#print axioms payRows
end TreeThree.MiddleCut
end
