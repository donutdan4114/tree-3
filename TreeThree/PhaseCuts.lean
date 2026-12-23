import TreeThree.PhaseMono
import TreeThree.Optimum

/-! The last three cuts, including the size estimate for a one-fork
survivor after the first path. -/
namespace TreeThree.Phase
open TreeResearch StandardTree GlobalExchange
open CombLevels
open FinalLines (comp)
open TerminalAssembly (AtMostTwo TwoForks)
open Fixed (layer atLeast downLayer)
open NativeEndgame (member)
open OneFork (Shape)

variable {t : Nat} {xs : List (Tree 1)}

private theorem twoEq : TwoForks = layer 2 := by
  funext x
  apply propext
  constructor
  · rintro ⟨z,size,a,b⟩
    exact ⟨double z,⟨size.trans (cost (double z)),a,b⟩,rfl⟩
  rintro ⟨⟨a,runs⟩,rep,k⟩
  change runs.length = 2 at k
  obtain ⟨i,j,rfl⟩ := List.length_eq_two.mp k
  exact ⟨(a,i,j),rep.1.trans (cost _).symm,rep.2⟩

theorem nativeSingle {x : Tree 1} {s : Shape} :
    NativeEndgame.Represents x s ↔ Represents x (single s) := by
  unfold NativeEndgame.Represents Represents
  rw [← singleNative,← cost]

theorem singleEq : member = fun x => layer 0 x ∨ layer 1 x := by
  funext x
  apply propext
  constructor
  · rintro ⟨s,rep⟩
    cases s with
    | path a => exact .inl ⟨_,nativeSingle.mp rep,rfl⟩
    | fork i j => exact .inr ⟨_,nativeSingle.mp rep,rfl⟩
  rintro (⟨⟨a,runs⟩,rep,k⟩|⟨⟨a,runs⟩,rep,k⟩)
  · have := List.length_eq_zero_iff.mp (show runs.length = 0 from k)
    subst runs
    exact ⟨.path a,nativeSingle.mpr rep⟩
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (show runs.length = 1 from k)
  exact ⟨.fork a b,nativeSingle.mpr rep⟩

private theorem either {A B : Tree 1 → Prop} (h : Extends A) (g : Extends B) :
    Extends (fun x => A x ∨ B x) := by
  intro x m
  rcases m with m|m
  · obtain ⟨y,n,e⟩ := h x m
    exact ⟨y,.inl n,e⟩
  obtain ⟨y,n,e⟩ := g x m
  exact ⟨y,.inr n,e⟩

private theorem singleExtends : Extends member := by
  rw [singleEq]
  exact either (layerExtends 0) (layerExtends 1)

private theorem twoExtends : Extends AtMostTwo := by
  unfold AtMostTwo
  rw [twoEq]
  exact either (layerExtends 2) singleExtends

theorem threeCut (big : 4096 ≤ t) (opt : Best t Full xs) :
    ∃ a b, xs = a ++ b ∧ Best t (atLeast 3) a ∧ Best (t + a.length) AtMostTwo b := by
  have left : Outside Full VerifiedCombExchange.Ideal = atLeast 3 := by
    funext x
    exact propext ⟨fun h => VerifiedCombExchange.isLarge h.1 h.2,fun h =>
      ⟨let ⟨s,rep,_⟩ := h; ⟨s,rep⟩,VerifiedCombExchange.excluded h⟩⟩
  have right : Inside Full VerifiedCombExchange.Ideal = AtMostTwo := by
    funext x
    exact propext ⟨fun h => VerifiedCombExchange.isSmall h.1 h.2,fun h =>
      ⟨let ⟨s,rep,_⟩ := smallFull h; ⟨s,rep⟩,VerifiedCombExchange.included h⟩⟩
  obtain ⟨a,b,e,f,g⟩ := cut VerifiedCombExchange.down
    (VerifiedCombExchange.affordable t big) left right twoExtends opt
  exact ⟨a,b,e,f,by rw [f.2.2]; exact g⟩

theorem twoCut (big : 4096 ≤ t) (opt : Best t AtMostTwo xs) :
    ∃ a b, xs = a ++ b ∧ Best t (layer 2) a ∧ Best (t + a.length) member b := by
  obtain ⟨a,b,e,f,g⟩ := cut VerifiedFinalExchange.lowerIdeal
    (VerifiedFinalExchange.affordable t big) VerifiedFinalExchange.OutsideEq
    VerifiedFinalExchange.InsideEq singleExtends opt
  exact ⟨a,b,e,by rw [← twoEq]; exact f,by rw [f.2.2]; exact g⟩

private theorem pathInside : Inside member (downLayer 0) = layer 0 := by
  funext x
  rw [singleEq]
  apply propext
  constructor
  · rintro ⟨h,k⟩
    rcases h with p|⟨w,rep,fw⟩
    · exact p
    have := Fixed.downBound rep k
    omega
  exact fun h => ⟨.inl h,Fixed.inDown h⟩

private theorem pathOutside : Outside member (downLayer 0) = layer 1 := by
  funext x
  rw [singleEq]
  apply propext
  constructor
  · rintro ⟨p|q,k⟩
    · exact (k (Fixed.inDown p)).elim
    exact q
  intro h
  refine ⟨.inr h,?_⟩
  obtain ⟨w,rep,fw⟩ := h
  intro k
  have := Fixed.downBound rep k
  omega

/-- If a one-fork tree avoids a preceding path, it can have at most
as many vertices as that path. -/
theorem pathBound {x y : Tree 1} (a : layer 0 x) (b : layer 1 y)
    (avoid : ¬ Nonempty (Embedding x y)) : y.n ≤ x.n := by
  obtain ⟨⟨k,xs⟩,rep,hx⟩ := a
  obtain ⟨⟨i,ys⟩,rep',hy⟩ := b
  have := List.length_eq_zero_iff.mp (show xs.length = 0 from hx)
  subst xs
  obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp (show ys.length = 1 from hy)
  have u := (nativeSingle (s:=.path k)).mpr rep
  have v := (nativeSingle (s:=.fork i j)).mpr rep'
  have stop : ¬ k ≤ i+j+1 :=
    fun le => avoid (comp u.2.1 (comp ((NativeEndgame.order (.path k) (.fork i j)).mpr le) v.2.2))
  rw [v.1,u.1,NativeEndgame.cost,NativeEndgame.cost,OneFork.weight,OneFork.weight]
  omega

theorem pathAffordable (t : Nat) : Affordable t member (downLayer 0) := by
  intro pre y rest play perm _ _ first x m late
  have path : layer 0 y := by
    rw [← pathInside]
    exact ⟨perm _ (List.mem_append_right _ (.head _)),first⟩
  have fork : layer 1 x := by
    rw [← pathOutside]
    exact ⟨perm _ (List.mem_append_right _ (.tail _ m)),late⟩
  have tail := (splitLegal play).2.1
  exact (pathBound path fork (tail.2.1 _ m)).trans tail.1

theorem pathCut (opt : Best t member xs) :
    ∃ a b, xs = a ++ b ∧ Best t (layer 1) a ∧ Best (t + a.length) (layer 0) b := by
  obtain ⟨a,b,e,f,g⟩ := cut (Fixed.ideal 0) (pathAffordable t)
    pathOutside pathInside (layerExtends 0) opt
  exact ⟨a,b,e,f,by rw [f.2.2]; exact g⟩

#print axioms pathCut
#print axioms threeCut
#print axioms twoCut
end TreeThree.Phase
