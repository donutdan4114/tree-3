import TreeThree.ExtraCapGainPair

/-! A single spare turn before the pure phase amplifies twice, once
at each of the first two one-colour blocks. -/
namespace TreeThree.ExtraCap
open TreeResearch GlobalExchange Upper Bracket
open MultiOrder (W)
open BinarySplit (v low)
open FriedmanOrderBridge (TREE)

def credit := Gain.gain 7 1

theorem ample : 8 ≤ credit := Gain.enough 7 1

theorem shifted :
    TREEn.u 0 + credit ≤ LowFork.finish (Ternary.finish (W 0+1)) := by
  have big : 8 ≤ W 0 := (PhaseBounds.early.trans (Nat.le_succ _)).trans PhaseBounds.floorW
  have h : v 0 + 8 ≤ Ternary.finish (W 0+1) := Gain.moreHigh (by omega : 4 ≤ W 0)
  have fit : 5 ≤ v 0 := by unfold v; omega
  have b := Gain.moreLow fit 7 1
  rw [LowFork.atV] at b
  apply b.trans
  have a : v 0 + 7 + 1 ≤ Ternary.finish (W 0+1) := by omega
  exact Nat.add_le_add a (FundingTail.peakMono low a)

theorem amplifiedRoom :
    score (TREEn.u 0 + credit) + 1 ≤ W 0 + 1 + peak (W 0+1) (fun _ : Tree 1 => True) := by
  rw [scoreClose (by have := Optimum.large 0; omega)]
  exact (ClockMath.closeMono shifted).trans (Ternary.onward _)

open NativeChildren
open Upper.Collapse (bare bareValid bareReflect bareSize)

private noncomputable def simple (T : Tree 1) := bare (BinaryNative.top (MultiOrder.mono (1 : Fin 2) T))

private theorem see {S T : Tree 1} (e : Emb (simple S) (simple T)) : Nonempty (Embedding S T) := by
  apply (MultiOrder.monoOrder (1 : Fin 2) _ _).mp
  apply BinaryNative.whole.mp
  exact bareReflect (Y:=0) _ _ (fun _ _ => by change (1 : Fin 2) ≠ 0; decide)
    (fun _ _ => by change (1 : Fin 2) ≠ 0; decide) e

theorem pureRoom {h} (r : Ready h) :
    W 0 + 1 + peak (W 0+1) (fun _ : Tree 1 => True) ≤ h := by
  obtain ⟨a,⟨pool⟩,bound⟩ := r
  obtain ⟨xs,ok,len,adm,wide⟩ := pool.colourBlock
  obtain ⟨ys,play,_,sz⟩ := (peakSpec (W 0+1) (fun _ : Tree 1 => True)).1
  have post : Legal Emb cost (W 0+1) (ys.map simple) := by
    refine TreeResearch.transfer simple see ?_ play
    intro x
    rw [simple,bareSize]
    exact (full (MultiOrder.mono (1 : Fin 2) x)).le
  have good : ∀ y∈ys.map simple, Valid U y := by
    intro y m
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
    exact bareValid _
  rw [←len] at post
  have lim := (raw ok post adm wide good).trans bound
  rw [List.length_map,sz,len] at lim
  exact lim

theorem amplified {h} (r : Ready h) : score (TREEn.u 0+credit) + 1 ≤ h :=
  amplifiedRoom.trans (pureRoom r)

theorem shiftedLimit : score (TREEn.u 0+credit) ≤ FourLabels.limit := by
  have a := amplified three
  have b := amplified fork
  have c := amplified payload
  have d := amplified four
  unfold FourLabels.limit PayloadBound.limit SingleCeiling.limit
  omega

theorem margin : TREEn.u 0 + credit ≤ FourLabels.top :=
  (inverse (by have := Optimum.large 0; have h := shiftedLimit
               have k := grows (TREEn.u 0+credit); omega) _).mp shiftedLimit

def refined := FourLabels.top - credit

theorem refinedBounds :
    TREEn.u 0 ≤ refined ∧ refined < ExtraCap.top ∧ TREE 3 ≤ score refined ∧
      score refined < score ExtraCap.top := by
  have h := margin
  have u := Optimum.large 0
  have k := ample
  have a : TREEn.u 0 ≤ refined := by unfold refined; omega
  have b : refined < ExtraCap.top := by unfold refined ExtraCap.top; omega
  exact ⟨a,b,by rw [formula]; exact Bracket.mono a,strict (by omega) b⟩

theorem refinedPacked : TREE 3 = Packed.value (score refined) := by
  apply Packed.formula
  rw [←FriedmanOrderBridge.TREE_eq_native]
  exact refinedBounds.2.2.1

#print axioms shifted
#print axioms amplified
#print axioms margin
#print axioms refinedBounds
#print axioms refinedPacked
end TreeThree.ExtraCap
