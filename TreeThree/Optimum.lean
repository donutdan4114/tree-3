import TreeThree.Comb
import TreeThree.Exchange
import TreeThree.OddChart

/-! Evaluation of the entire comb stage using the two-argument
Ackermann function. No maximization is needed after the starting turn u. -/
namespace TreeThree.Optimum
open TreeResearch CombLevels GlobalExchange
open CombReplay (tower)
open FriedmanOrderBridge (TREE)

theorem odd {m : Nat} (hm : 64 ≤ m) : Fixed.CanPostpone (2*m+3) m := by
  intro pre cut xs legal allow maximal before atCut T hT outside
  have high : Fixed.atLeast (m+1) T := by
    rw [←Fixed.outsideEq]
    exact ⟨allow T (List.mem_append_right _ (.tail _ hT)),outside⟩
  cases pre with
  | nil =>
    have first : Fixed.layer m cut := by
      rw [←Fixed.insideEq]
      exact ⟨allow cut (by simp),atCut⟩
    have cap := OddChart.opening hm (xs:=xs) legal first
      (fun Y hy => allow Y (.tail _ hy))
    have best := Alternatives.doubleLayer (2*m+3) m
    have eq : Layers.step (m+1) (2*m+3) = 2*m+4 := by
      unfold Layers.step
      rw [if_neg (by omega),if_pos (by omega)]
    rw [eq,←maximal,List.nil_append] at best
    exact (Nat.not_le_of_lt cap best).elim
  | cons Y ys =>
    have first : Fixed.atLeast (m+1) Y := by
      rw [←Fixed.outsideEq]
      exact ⟨allow Y (.head _),before Y (.head _)⟩
    obtain ⟨s,a,fs⟩ := first
    obtain ⟨w,b,fw⟩ := high
    have fee := legal.1
    rw [a.1,OddChart.size] at fee
    exact (legal.2.1 T (List.mem_append_right _ (.tail _ hT))
      (Fixed.spineEmbeds a b (by rw [OddChart.spine]; omega))).elim

theorem postpone {u m : Nat} (big : 4096 ≤ u) (lo : 3 ≤ m) (hi : m < Layers.top u) :
    Fixed.CanPostpone u m := by
  by_cases fit : 2*m+4 ≤ u
  · exact Exchange.postpone Interleave.bound big lo fit
  · unfold Layers.top at hi
    rw [show u=2*m+3 by omega]
    exact odd (by omega)

theorem exactComb {u : Nat} (big : 4096 ≤ u) :
    u + peak u ThreeOrMore = Layers.endpoint u :=
  Fixed.endpoint_of_postponement GeneralLex.sharp u (by omega) (fun _ => postpone big)

theorem large (r : Nat) : 4096 ≤ TREEn.u r := by
  unfold TREEn.u
  have := MultiOrder.large r
  have := DecimalReduction.magnitude
  omega

/-- The unknown input is the endpoint of the noncomb game. -/
theorem height (r : Nat) : TREEn.w r = Layers.endpoint (TREEn.u r) := exactComb (large r)

theorem tree (r : Nat) :
    TREE (r+3) = 4 * tower (Layers.endpoint (TREEn.u r) - 3) - 1 := by
  rw [FriedmanOrderBridge.TREE_eq_native, (TREEn.identity r).2, height]
  all_goals rfl

#print axioms exactComb
#print axioms height
#print axioms tree
end TreeThree.Optimum
