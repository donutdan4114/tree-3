import TreeThree.TrimBound

/-! If D is sufficient for the original game, the upper recursion at
turn four needs only the fork branch. The terminal bag consists of
two singletons. This selects the branch before taking the maximum. -/
namespace TreeThree.SingleCeiling
open TreeResearch GlobalExchange Small Opening Upper
open OpeningCeiling (fork void)
open Upper.Collapse (code pack forest bare Avoid)
open StandardTree (Point Branch branches pointAt)
open FriedmanOrderBridge (TREE)

private abbrev fanTree : Bi := OpeningHC.D.2
private abbrev centre : Point 2 := ⟨fanTree, (0 : Fin 3)⟩

theorem atCentre : NativeAddresses.root fanTree = (0 : Fin 3) := by
  have h : ∀ i : Fin 3, fanTree.meet i (0 : Fin 3) = (0 : Fin 3) := by decide
  exact (NativeAddresses.above fanTree (0 : Fin 3)).symm.trans (h _)

private theorem noBranch (i : Branch centre) : branches (pointAt centre i) = [] := by
  have flat : ∀ j k : Fin 3, (0 : Fin 3) ≠ j → fanTree.meet j k = j → j=k := by decide
  cases h : branches (pointAt centre i) with
  | nil => rfl
  | cons j _ => exact (j.property.2.1 (flat i.val j.val i.property.2.1 j.property.1)).elim

theorem degree : (branches centre).length = 2 := by
  have tot : NativeChildren.mass centre = 3 := by
    have f := NativeChildren.full fanTree
    rw [atCentre] at f
    exact f
  have childSize (i : Branch centre) : NativeChildren.mass (pointAt centre i) = 1 := by
    rw [NativeChildren.split,noBranch]
    rfl
  rw [NativeChildren.split] at tot
  simp only [childSize,List.map_const',List.sum_replicate_nat,Nat.mul_one] at tot
  omega

theorem packedFork : code 0 OpeningHC.D.2 =
    .node (some 0) (.bag [.node none .unit [],.node none .unit []]) [] := by
  have leaf (i : Branch centre) : bare (pointAt centre i) = .node none .unit [] := by
    rw [bare,noBranch]
    rfl
  have payload : forest centre = [.node none .unit [],.node none .unit []] := by
    simp only [forest,leaf,List.map_const',degree]
    rfl
  unfold code
  rw [atCentre]
  change pack 0 centre = _
  rw [pack,if_pos (show centre.tree.colour centre.root = 0 from rfl),payload]

theorem forkCover : Covers D fork (code 0 OpeningHC.D.2) := by
  have one : Covers U void (.node none .unit []) :=
    Covers.tree (starChange .unit .empty [] []) Covers.unit .nil
  rw [packedFork]
  exact Covers.tree
    (finiteChange .unit (.bag U) (bagCover U [void,void]) [] [] [] rfl)
    (Covers.bag (.cons one (.cons one .nil))) .nil

private theorem avoid {T : Bi} (h : ¬ E OpeningHC.D.1 T) : Avoid 0 0 T :=
  fun i j a b c d => h (edge_iff.mpr ⟨i,j,c,d,a,b⟩)

private theorem collapsed {xs : List Bi} {n : Nat} (leg : TreeLegal n xs)
    (all : ∀ T ∈ xs, Avoid 0 0 T) : Legal Emb cost n (xs.map (code 0)) := by
  induction xs generalizing n with
  | nil => trivial
  | cons T ts ih =>
    refine ⟨(Upper.Collapse.size 0 T) ▸ leg.1,?_,
      ih leg.2.2 (fun _ m => all _ (.tail _ m))⟩
    intro z h e
    obtain ⟨W,m,rfl⟩ := List.mem_map.mp h
    exact leg.2.1 _ m (Upper.Collapse.reflect (all T (.head _)) (all W (.tail _ m)) e)

theorem sequence : Sequence fork 4 (score OpeningLift.anyTree OpeningHC.D) := by
  obtain ⟨xs,ok,all,len⟩ := (peakSpec 4 (after OpeningLift.anyTree OpeningHC.D)).1
  have initial : Avoid 0 0 OpeningHC.D.2 :=
    avoid (Pairs.valid (OpeningTwo.sub (p:=OpeningHC.D) (by simp [OpeningTwo.two]))).2.2.2.2
  obtain ⟨r,reflect,rep⟩ := forkCover
  have keep (z : Raw) (m : z ∈ xs.map (code 0)) : Represents fork r z := by
    obtain ⟨T,k,rfl⟩ := List.mem_map.mp m
    exact rep _ (Upper.Collapse.packValid 0 _) (fun e => (all T k).2.2
      (Upper.Collapse.reflect initial (avoid (all T k).2.1) e))
  obtain ⟨ys,leg,valid,l,_⟩ := Upper.lift
    (collapsed ok (fun _ k => avoid (all _ k).2.1)) reflect keep
  exact ⟨ys,leg,valid,l.trans ((List.length_map _).trans len)⟩

theorem scoreCap : 4 + score OpeningLift.anyTree OpeningHC.D ≤ Trim.bound fork 4 :=
  Trim.cap sequence

def limit := min (Trim.bound three 1) (Trim.bound fork 4) - 1
def high := Bracket.last limit

theorem comparison : limit ≤ Trim.limit := by
  unfold limit Trim.limit OpeningCeiling.fromBranches
  omega

variable (opening : TREE 3 = 3 + score OpeningLift.anyTree OpeningHC.D)
include opening

theorem upper : TREE 3 ≤ limit := by
  have a := Trim.native
  have b := scoreCap
  unfold limit
  omega

theorem interval :
    Bracket.low ≤ TREEn.u 0 ∧ TREEn.u 0 ≤ high ∧ high ≤ Trim.high := by
  have h := upper opening
  have m := comparison
  have c : 8 ≤ TREE 3 := Bracket.enough.trans BandTail.lower
  have below := Bracket.inverse (by omega : 7 ≤ limit) (TREEn.u 0)
  have cap := (Bracket.inverse (by omega : 7 ≤ limit) high).mpr (Nat.le_refl _)
  refine ⟨Bracket.interval.1,below.mp (Bracket.formula ▸ h),?_⟩
  exact (Bracket.inverse (by omega : 7 ≤ Trim.limit) high).mp (cap.trans m)

theorem bounds :
    Bracket.score Bracket.low ≤ TREE 3 ∧ TREE 3 ≤ Bracket.score high ∧
    Bracket.score high ≤ Bracket.score Trim.high ∧ Bracket.score high ≤ limit ∧
    limit ≤ Trim.limit := by
  obtain ⟨_,a,b⟩ := interval opening
  have c : 8 ≤ limit := Bracket.enough.trans (BandTail.lower.trans (upper opening))
  refine ⟨Bracket.bounds.2.1,?_,Bracket.mono b,?_,comparison⟩
  · rw [Bracket.formula]
    exact Bracket.mono a
  exact (Bracket.inverse (by omega : 7 ≤ limit) high).mpr (Nat.le_refl _)

theorem packed : TREE 3 = Packed.value (Bracket.score high) := by
  apply Packed.formula
  rw [←FriedmanOrderBridge.TREE_eq_native]
  exact (bounds opening).2.1

#print axioms packedFork
#print axioms sequence
#print axioms scoreCap
#print axioms comparison
#print axioms bounds
#print axioms packed
end TreeThree.SingleCeiling
