import TreeThree.ExtraCapHistory

/-! Recover the exact score function of a full descending comb block
when it begins one turn later than usual. -/
namespace TreeThree.ExtraCap
open TreeResearch GlobalExchange Upper
open MultiOrder (W mono monoOrder)
open BinarySplit (v high low)
open CombReplay (tower)
open Layers (endpoint run step top)

theorem scoreClose {t} (big : 6 ≤ t) :
    Bracket.score t + 1 = Cascade.close t := by
  have size : t ≤ endpoint t := Layers.run_more 3 t (Nat.zero_le _)
  have d : 2 ≤ top t := by unfold top; omega
  have last : Cascade.close t = 2 * step 1 (step 2 (endpoint t)) := by
    rw [MarkerGrowth.closeDouble]
    congr 1
    unfold endpoint
    conv => lhs; arg 2; rw [show top t = top t - 2 + 1 + 1 by omega]
    rw [run,run]
  have second : step 2 (endpoint t) = tower (endpoint t - 4) + 2 := by
    rw [step,if_neg (by omega),if_neg (by omega)]
    have k := Bound.ack_four (endpoint t - 6)
    rw [show endpoint t - 6 + 2 = endpoint t - 4 by omega] at k
    change Bound.ack 4 (endpoint t - 6) + 5 = _
    omega
  have first (m) (large : 4 ≤ m) : step 1 m = 2^(m-1) := by
    rw [step,if_neg (by omega),if_neg (by omega)]
    change Bound.ack 3 (m-4)+3 = _
    rw [Bound.ack_three,show m-4+3=m-1 by omega]
  have good := Layers.step_advances 2 (endpoint t)
  rw [last,first _ (by omega), second,Bracket.score]
  have eq : tower (endpoint t - 3) = 2 ^ (tower (endpoint t - 4)) := by
    rw [show endpoint t - 3 = endpoint t - 4 + 1 by omega]; rfl
  rw [eq,show tower (endpoint t - 4) + 2 - 1 = tower (endpoint t - 4) + 1 by omega,Nat.pow_succ]
  have := Nat.pow_pos (show 0 < 2 by decide) (n:=tower (endpoint t - 4))
  omega

private theorem longer {s t} (le : s ≤ t) (A : Tree 1 → Prop) :
    peak s A ≤ peak t A := by
  obtain ⟨xs,ok,p,l⟩ := (peakSpec s A).1
  exact l.symm.le.trans ((peakSpec t A).2 xs (relax ok le) p)

theorem scoreRoom :
    Bracket.score (TREEn.u 0+1) + 1 ≤ W 0 + 1 + peak (W 0+1) (fun _ : Tree 1 => True) := by
  rw [scoreClose (by have := Optimum.large 0; omega)]
  apply Nat.le_trans _ (Ternary.onward _)
  apply ClockMath.closeMono
  rw [BinarySplit.endpoint]
  have step : v 0 + 1 ≤ Ternary.finish (W 0+1) := by
    unfold v Ternary.finish
    have : peak (W 0) high ≤ peak (W 0+1) high := longer (Nat.le_succ (W 0)) high
    omega
  have adj := longer ((Nat.le_succ _).trans step) low
  omega

open StandardTree NativeChildren
open Upper.Collapse (bare bareValid bareReflect bareSize)

private noncomputable def plain (T : Tree 1) := bare (BinaryNative.top (mono (1 : Fin 2) T))

private theorem see {S T : Tree 1} (e : Emb (plain S) (plain T)) : Nonempty (Embedding S T) := by
  apply (monoOrder (1 : Fin 2) _ _).mp
  apply BinaryNative.whole.mp
  exact bareReflect (Y:=0) _ _ (fun _ _ => by change (1 : Fin 2) ≠ 0; decide) (fun _ _ => by change (1 : Fin 2) ≠ 0; decide) e

theorem ending :
    ∃ ys, Legal Emb cost (W 0+1) ys ∧ (∀ z∈ys, Valid U z) ∧
      Bracket.score (TREEn.u 0+1) + 1 ≤ W 0+1+ys.length := by
  obtain ⟨xs,ok,_,len⟩ := (peakSpec (W 0+1) (fun _ : Tree 1 => True)).1
  refine ⟨xs.map plain,TreeResearch.transfer plain see ?_ ok,?_,?_⟩
  · intro x
    rw [plain,bareSize]
    exact (full (mono (1 : Fin 2) x)).le
  · intro z m
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp m
    exact bareValid _
  rw [List.length_map,len]
  exact scoreRoom

#print axioms scoreClose
#print axioms ending
end TreeThree.ExtraCap
