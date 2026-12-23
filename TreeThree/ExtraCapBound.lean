import TreeThree.ExtraCapWeighted

/-! The colour block of an optimal history contains a branching move.
Use that move to finance a longer pure ending in each upper calculation. -/
namespace TreeThree.ExtraCap
open TreeResearch GlobalExchange Upper
open Small (Bi E hit)
open NativeBranches (real)
open MultiOrder (W)
open DModel (view)
open Fifth (Follow allowed)
open PayloadCode (Free Ordered)

namespace Pool
variable {b : Code} (pool : Pool b 4) {p Y : Bi}

noncomputable def emit (T : Bi) := pool.write (view T)

private theorem free {T} (h : allowed hit p Y T) : Free p (view T) ∧ Free Y (view T) := by
  have e := (DModel.original h.1.1).2
  exact ⟨fun k => h.1.2 (ProfileTrees.law.trans k e),fun k => h.2 (ProfileTrees.law.trans k e)⟩

theorem play (m : Follow p Y) {n} {xs : List Bi}
    (ok : TreeLegal n xs) (adm : ∀ T∈xs, allowed hit p Y T) :
    Legal Emb cost n (xs.map pool.emit) := by
  induction xs generalizing n with
  | nil => trivial
  | cons T xs ih =>
    have a := adm T (.head _)
    obtain ⟨u,v⟩ := free a
    refine ⟨(pool.size m _ u v).trans ((DModel.size a.1.1).le.trans ok.1),?_,
      ih ok.2.2 (fun S k => adm S (.tail _ k))⟩
    intro z mz e
    obtain ⟨S,k,rfl⟩ := List.mem_map.mp mz
    have d := adm S (.tail _ k)
    obtain ⟨r,t⟩ := free d
    have order : Ordered p := fun ha hb ax ay le =>
      PayloadOrder.reflect (Fifth.ok m).1 ha hb ax ay le
    have cmp := (NativeBranches.exact ..).mp (pool.writeReflect m order u r v t e)
    exact ok.2.1 S k (ProfileTrees.law.trans (DModel.original a.1.1).1
      (ProfileTrees.law.trans cmp (DModel.original d.1.1).2))

theorem colourBlock (pool : Pool b 4) :
    ∃ xs, Legal Emb cost 6 xs ∧ 6 + xs.length = W 0 ∧
      (∀ z∈xs, Valid (Lang b) z ∧ Red z) ∧ (∃ z∈xs, Wide z)  := by
  obtain ⟨p,Y,m,_,clock,_⟩ := Fifth.joint
  obtain ⟨xs,ok,adm,len⟩ := (peakSpec 6 (allowed hit p Y)).1
  refine ⟨xs.map pool.emit,pool.play m ok adm,?_,?_,?_⟩
  · rw [List.length_map,len]
    exact clock.symm
  · intro z mz
    obtain ⟨T,h,rfl⟩ := List.mem_map.mp mz
    have a := adm T h
    exact ⟨pool.writeValid m (free a).1 (free a).2,pool.red (DModel.mark a.1.1)⟩
  have best : Phase.Best 6 (allowed hit p Y) xs := ⟨ok,adm,len⟩
  obtain ⟨T,h,e,k⟩ := MustPlay.initial best (witnessOk m) (show 3 ≤ 6 by decide)
  obtain ⟨into,back⟩ := DModel.original (adm T h).1.1
  refine ⟨pool.emit T,List.mem_map_of_mem h,pool.wide ?_ ?_⟩
  · exact (NativeBranches.exact ..).mpr (ProfileTrees.law.trans e into)
  exact ProfileTrees.mono (ProfileTrees.law.trans back k)

end Pool

open Bracket
open FriedmanOrderBridge (TREE)

/-- One common score bound at all four initial grammar calculations. -/
theorem reserve {h} (r : Ready h) : score (TREEn.u 0+1) + 1 ≤ h := by
  obtain ⟨a,⟨pool⟩,bound⟩ := r
  obtain ⟨xs,ok,len,adm,wide⟩ := pool.colourBlock
  obtain ⟨ys,tail,pure,sz⟩ := ending
  rw [←len] at sz tail
  exact sz.trans ((raw ok tail adm wide pure).trans bound)

theorem extra : score (TREEn.u 0+1) ≤ FourLabels.limit := by
  have a := reserve three
  have b := reserve fork
  have c := reserve payload
  have d := reserve four
  unfold FourLabels.limit PayloadBound.limit SingleCeiling.limit
  omega

theorem room : TREEn.u 0 + 1 ≤ FourLabels.top :=
  (inverse (by have := Optimum.large 0; have h := extra
               have k := grows (TREEn.u 0+1); omega) _).mp extra

def top := FourLabels.top - 1

theorem bounds :
    BoostWindow.uLow ≤ TREEn.u 0 ∧ TREEn.u 0 ≤ top ∧ top < FourLabels.top ∧
    score BoostWindow.uLow ≤ TREE 3 ∧ TREE 3 ≤ score top ∧
    score top < score FourLabels.top ∧ score FourLabels.top ≤ FourLabels.limit := by
  have a := room
  have b := Optimum.large 0
  have c : TREEn.u 0 ≤ top := by unfold top; omega
  have d : top < FourLabels.top := by unfold top; omega
  exact ⟨FourLabels.interval.1,c,d,FourLabels.bounds.2.2.1,by rw [formula]; exact mono c,
    strict (by omega) d,FourLabels.bounds.2.2.2.2.2.1⟩

theorem packed : TREE 3 = Packed.value (score top) := by
  apply Packed.formula
  rw [←FriedmanOrderBridge.TREE_eq_native]
  exact bounds.2.2.2.2.1

#print axioms Pool.colourBlock
#print axioms reserve
#print axioms extra
#print axioms room
#print axioms bounds
#print axioms packed
end TreeThree.ExtraCap
