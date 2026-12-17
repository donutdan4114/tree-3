import NativeChartOrder
import OuterHistory

namespace NativeChartTheorem
open TreeResearch StandardTree GlobalExchange CombLevels FinalLines NativeCharts NativeChartExtraction
open BinaryNative (top)
open NativeChartBounds (degreeNative heightBound capacity)

def Z (v : Nat) := (2*v+1)^(v+1)
noncomputable def form (T : Tree 1) := describe (top T)
noncomputable def tag (T : Tree 1) := NativeChartLabels.tag (form T)
noncomputable def slots (T : Tree 1) := coords (form T)

theorem slotCosts (T : Tree 1) : (slots T).sum≤T.n := by
  have bound := NativeChartOrder.weight (form T)
  unfold form at bound
  rw [nodeCount,NativeChildren.full] at bound
  exact bound

theorem compare (S T : Tree 1) (eq : tag S=tag T) (fit : CombReplay.fits (slots S) (slots T)) : E S T := by
  have cmp := NativeChartOrder.chartOrder (form S) (form T) (NativeChartLabels.tagEq eq) fit
  exact BinaryNative.whole.mp (NativeGraft.comp (describes (top S)).1.1
    (NativeGraft.comp (BinaryNative.whole.mpr ((NativeBranches.exact ..).mp cmp)) (describes (top T)).1.2))

private theorem paid {s : Nat} {pre : List (Tree 1)} (h : TreeLegal s pre) : ∀T∈pre,T.n≤s+pre.length := by
  induction pre generalizing s with
  | nil => simp
  | cons X xs ih =>
    intro T mem
    rcases List.mem_cons.mp mem with rfl|inside
    · have a := h.1; simp only [List.length_cons]; omega
    · have a := ih h.2.2 _ inside; simp only [List.length_cons]; omega

theorem formBound {s : Nat} {pre rest : List (Tree 1)} {cut : Tree 1}
    (play : TreeLegal s (pre++cut::rest)) (optimal : (pre++cut::rest).length=peak s (fun _ : Tree 1 => True))
    (large : 2^999≤s) (comb : Full cut) (T : Tree 1) (hT : T∈rest) : size (form T)≤Z (s+pre.length) := by
  obtain ⟨⟨C,hC,ci⟩,⟨R,hR,ri⟩⟩ := OuterHistory.fanCuts play optimal large comb
  obtain ⟨prior,post,cross⟩ := splitLegal play
  have ca : ¬Below (top C) (top T) := fun e => cross C hC T (List.mem_cons_of_mem _ hT) (BinaryNative.whole.mp e)
  have ra : ¬Below (top R) (top T) := fun e => cross R hR T (List.mem_cons_of_mem _ hT) (BinaryNative.whole.mp e)
  have oa : ¬Below (top cut) (top T) := fun e => post.2.1 T hT (BinaryNative.whole.mp e)
  exact capacity (form T) (degreeNative (top T) (paid prior _ hC) (paid prior _ hR) ci ri ca ra)
    (Nat.le_trans (heightBound comb post.1 (top T) oa) (Nat.le_succ _))

noncomputable def charts {s : Nat} {pre rest : List (Tree 1)} {cut : Tree 1}
    (play : TreeLegal s (pre++cut::rest)) (optimal : (pre++cut::rest).length=peak s (fun _ : Tree 1 => True))
    (large : 2^999≤s) (comb : Full cut) :
    OuterCharts.Chart rest (4^(Z (s+pre.length)+1)) (3*Z (s+pre.length)) where
  tag := tag
  slots := slots
  tags T h := NativeChartLabels.tagBound (form T) (formBound play optimal large comb T h)
  width T h := by
    change (coords (form T)).length≤_
    rw [NativeChartLabels.width]
    exact Nat.mul_le_mul_left 3 (formBound play optimal large comb T h)
  cost T _ := slotCosts T
  sound S _ T _ := compare S T

theorem budget {v : Nat} (big : 4096≤v) :
    4^(Z v+1)≤SortedSupply.E 4 v ∧ 3*Z v≤SortedSupply.E 4 v := by
  have b := OuterReserveBudget.charts big
  have low : 3≤4^((v+1)^(v+1)+1)+1 := by
    have := Nat.pow_le_pow_right (by decide : 0<4) (show 1≤(v+1)^(v+1)+1 by omega)
    omega
  exact ⟨Nat.le_trans (Nat.pow_le_pow_left (by decide : 4≤16) _) b.2,
    Nat.le_trans (Nat.mul_le_mul_right (Z v) low) b.1⟩

#print axioms charts
#print axioms budget
end NativeChartTheorem
