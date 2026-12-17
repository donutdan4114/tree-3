import PairNative
import ChartCore
import OrdinaryQuadrant

namespace ColourReserve
open TreeResearch
open NativeBranches NativeComb CompilerMarkers

def arm (v : OrdinaryQuadrant.Cell) := tree (ChartCore.spine v.1 [v.2])
def arms (d : Nat) (v : OrdinaryQuadrant.Cell) :=
  PairContainers.fields (arm v) (fun _ : Fin d => leaf)
def fan (d : Nat) (v : OrdinaryQuadrant.Cell) := graft 0 (arms d v)
def raised (n d : Nat) (v : OrdinaryQuadrant.Cell) := MarkerRank.stem n (fan d v)

theorem armCost (v : OrdinaryQuadrant.Cell) : (arm v).nodes.length=3+v.1+v.2 := by
  unfold arm; rw [sizeTree,ChartCore.spineWord]
  have eq := CombReplay.wordCost v.1 [v.2]; simp [CombReplay.cost] at eq; omega

theorem fanCost (d : Nat) (v : OrdinaryQuadrant.Cell) : (fan d v).nodes.length=d+4+v.1+v.2 := by
  rw [fan,MarkerRank.sizeGraft,List.finRange_succ,List.map_cons,List.sum_cons,List.map_map]
  have h (j : Fin d) : ((arms d v) j.succ).nodes.length=1 := rfl
  change 1+((arm v).nodes.length+_)=_
  simp only [Function.comp_def,h,List.map_const',List.sum_replicate_nat,List.length_finRange,Nat.mul_one,armCost]; omega

theorem armOrder {v w : OrdinaryQuadrant.Cell} (e : Enters (arm v) (arm w)) : OrdinaryQuadrant.below v w := by
  have h := (exactWords ..).mp e; rw [ChartCore.spineWord,ChartCore.spineWord,←CombFrontier.greedy_exact] at h
  obtain ⟨a,b,_⟩ := CombReplay.runsReflect (by simp) h
  exact ⟨a,b⟩

theorem binaryWord (w : List Bool) : PairNative.Degree 2 (tree w) := by
  induction w with
  | nil => exact PairNative.leafDegree 2
  | cons x xs ih =>
    apply PairNative.graftDegree (NativeComb.arms x (tree xs)) (by cases x <;> decide)
    intro i; unfold NativeComb.arms; split
    · exact ih
    · exact PairNative.leafDegree 2

theorem noHighArm {d : Nat} (large : 2≤d) (v : OrdinaryQuadrant.Cell) :
    ¬Enters (marker (d+1) 1) (arm v) := by
  have star : Enters (marker 3 1) (marker (d+1) 1) := by
    apply (constructorLaw ..).mpr
    exact Or.inl ⟨rfl,fun (i : Fin 3) => ⟨i.val,by have := i.isLt; omega⟩,
      fun i j h => Fin.ext (congrArg (fun k : Fin (d+1) => k.val) h),fun _ => ident _⟩
  exact fun e => binaryWord _ (compose star e)

theorem markerInFan (d : Nat) (v : OrdinaryQuadrant.Cell) : Enters (marker (d+1) 1) (fan d v) := by
  apply (constructorLaw ..).mpr
  exact Or.inl ⟨rfl,id,fun _ _ h => h,fun i => leafAt _⟩

theorem tiny {d : Nat} (large : 2≤d) (v : OrdinaryQuadrant.Cell) (j : Fin (d+1)) :
    ¬Enters (marker (d+1) 1) (arms d v j) := by
  cases j using Fin.cases with
  | zero => exact noHighArm large _
  | succ j => exact PairNative.leafDegree d

theorem fanOrder {d : Nat} (large : 2≤d) {v w : OrdinaryQuadrant.Cell}
    (e : Enters (fan d v) (fan d w)) : OrdinaryQuadrant.below v w := by
  rcases (constructorLaw ..).mp e with ⟨_,f,_,hit⟩|⟨j,dive⟩
  · have h := hit (0 : Fin (d+1))
    cases k : f 0 using Fin.cases with
    | zero => rw [k] at h; exact armOrder h
    | succ i =>
      rw [k] at h
      have bound := embSize h
      change (arm v).nodes.length≤1 at bound
      rw [armCost] at bound; omega
  · exact (tiny large w j (compose (markerInFan d v) dive)).elim

theorem separate {d : Nat} (large : 2≤d) (v w : OrdinaryQuadrant.Cell) :
    ¬Enters (raised 1 d v) (fan d w) := by
  intro e
  rcases (constructorLaw ..).mp e with ⟨_,f,_,hit⟩|⟨j,dive⟩
  · exact tiny large w (f 0) (compose (markerInFan d v) (hit 0))
  · exact tiny large w j (compose (compose (markerInFan d v) (MarkerRank.intoStem 1 (fan d v))) dive)

theorem raisedOrder {d : Nat} (large : 2≤d) {v w : OrdinaryQuadrant.Cell} (n : Nat)
    (e : Enters (raised n d v) (raised n d w)) : OrdinaryQuadrant.below v w := by
  have sub := compose (MarkerRank.intoStem n (fan d v)) e
  suffices peel : ∀ k, Enters (fan d v) (raised k d w) → Enters (fan d v) (fan d w) from fanOrder large (peel n sub)
  intro k; induction k with
  | zero => exact id
  | succ k ih =>
    intro h; obtain ⟨_,dive⟩ := forcedDive _ _ _ _ (by omega : 1<d+1) h
    exact ih dive

theorem phase (n d e : Nat) (large : 2≤d) : ∃ xs : List (TreeResearch.Tree 1),
    TreeLegal (n+d+4+e) xs ∧ (n+d+4+e)+xs.length+3=n+d+4+2^(e+2) ∧
    ∀ S∈xs, ∃ v, S=real (raised n d v) := by
  obtain ⟨⟨ys,good,len⟩,_⟩ := OrdinaryQuadrant.exactClock (e+1)
  have shift (t : Nat) (zs : List OrdinaryQuadrant.Cell) (ok : OrdinaryQuadrant.Play (t+1) zs) :
      TreeLegal (n+d+4+t) (zs.map (fun z => real (raised n d z))) := by
    induction zs generalizing t with
    | nil => trivial
    | cons v zs ih =>
      have fit : 1+v.1+v.2≤t+1 := ok.1
      refine ⟨?_,?_,by simpa only [Nat.add_assoc] using ih (t+1) ok.2.2⟩
      · change (MarkerRank.stem n (fan d v)).nodes.length≤_
        rw [MarkerRank.stemSize,fanCost]; omega
      · intro S hs emb
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hs
        exact ok.2.1 w hw (raisedOrder large n ((NativeBranches.exact ..).mpr emb))
  rw [show e+1+1=e+2 by omega] at len
  refine ⟨_,shift e ys good,by rw [List.length_map]; omega,?_⟩
  intro S hs; obtain ⟨v,_,rfl⟩ := List.mem_map.mp hs; exact ⟨v,rfl⟩
#print axioms phase
end ColourReserve
