import NativeChartLabels
namespace NativeChartOrder
open NativeCharts NativeChartLabels NativeComb NativeBranches
open NativeWQO (Sub)
open CombReplay (fits)

private theorem sumAppend (xs ys : List Nat) : (xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

/-- Node weight for a reconstructed list-graft. -/
theorem graftWeight (xs : List Mono) :
    (NativeChartExtraction.listGraft xs).nodes.length=1+(xs.map (fun s => s.nodes.length)).sum := by
  unfold NativeChartExtraction.listGraft; rw [MarkerRank.sizeGraft]
  have eq : (List.finRange xs.length).map (fun i => (xs.get i).nodes.length)=xs.map (fun s => s.nodes.length) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj; simp
  rw [eq]

theorem weight (f : Form) : (coords f).sum≤(build f).nodes.length := by
  cases f with
  | node k l e kids =>
    have a (xs : List Form) (each : ∀x∈xs, (coords x).sum≤(build x).nodes.length) :
        (xs.flatMap coords).sum≤((xs.map build).map (fun s => s.nodes.length)).sum := by
      induction xs with
      | nil => simp
      | cons x xs ih =>
        have head := each x (by simp)
        have tail := ih (fun y hy => each y (List.mem_cons_of_mem _ hy))
        simp only [List.flatMap_cons,sumAppend,List.map_cons,List.sum_cons]; omega
    have b := a kids (fun x _ => weight x)
    rw [coords,build,MarkerRank.stemSize]
    change _≤k+(NativeChartExtraction.listGraft (arms l e (kids.map build))).nodes.length
    rw [graftWeight]
    simp only [NativeCharts.arms,List.map_append,List.map_replicate,sumAppend,List.sum_replicate_nat,
      SortedFans.edgeSize,show leaf.nodes.length=1 from rfl,List.sum_cons,List.sum_nil,Nat.mul_one]
    omega
termination_by sizeOf f
decreasing_by have := List.sizeOf_lt_of_mem (by assumption); simp_all; omega

theorem splitFits {xs ys tail rest : List Nat} (len : xs.length=ys.length)
    (cmp : fits (xs++tail) (ys++rest)) : fits xs ys ∧ fits tail rest := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => exact ⟨True.intro,cmp⟩
    | cons => simp at len
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      have inner := ih (Nat.succ.inj len) cmp.2
      exact ⟨⟨cmp.1,inner.1⟩,inner.2⟩

theorem stemOrder {k l : Nat} {s t : Mono} (kle : k≤l) (sub : Enters s t) :
    Enters (MarkerRank.stem k s) (MarkerRank.stem l t) := by
  induction k generalizing l with
  | zero => exact compose sub (MarkerRank.intoStem l t)
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      apply (constructorLaw ..).mpr
      exact Or.inl ⟨rfl,id,fun _ _ e => e,fun _ => ih (by omega : k≤l)⟩

theorem appendSub {R : α→α→Prop} {a b c d : List α} (ab : Sub R a b) (cd : Sub R c d) :
    Sub R (a++c) (b++d) := by
  induction ab with
  | nil => exact cd
  | skip _ ih => exact .skip ih
  | take hit _ ih => exact .take hit ih

theorem repeatSub (s : Mono) {a b : Nat} (le : a≤b) : Sub Enters (List.replicate a s) (List.replicate b s) := by
  induction b generalizing a with
  | zero =>
    have az : a=0 := by omega
    subst a; exact .nil
  | succ b ih =>
    cases a with
    | zero => exact NativeWQO.nilSub _
    | succ a =>
      simp only [List.replicate_succ]
      exact .take (ident _) (ih (by omega))

theorem baseOrder {l e m n : Nat} {xs ys : List Mono} (le : l≤m) (en : e≤n) (kids : Sub Enters xs ys) :
    Enters (base l e xs) (base m n ys) := by
  have match_ := appendSub (appendSub (repeatSub leaf le) (repeatSub SortedFans.edgeTree en)) kids
  obtain ⟨f,inj,rel⟩ := BinaryClassification.subPositions match_
  exact (constructorLaw ..).mpr (Or.inl ⟨rfl,f,inj,rel⟩)

private theorem alignedKids (xs ys : List Form) (same : xs.map shape=ys.map shape)
    (cmp : fits (xs.flatMap coords) (ys.flatMap coords))
    (step : ∀x∈xs,∀ y, shape x=shape y → fits (coords x) (coords y) → Enters (build x) (build y)) :
    Sub Enters (xs.map build) (ys.map build) := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => exact .nil
    | cons => contradiction
  | cons x xs ih => cases ys with
    | nil => contradiction
    | cons y ys =>
      have pair := List.cons.inj same
      have len : (coords x).length=(coords y).length := by
        rw [width,width,←shapeCount,←shapeCount,pair.1]
      have parts := splitFits len cmp
      exact .take (step x (by simp) y pair.1 parts.1)
        (ih ys pair.2 parts.2 (fun z hz => step z (List.mem_cons_of_mem _ hz)))

theorem chartOrder (f g : Form) (same : shape f=shape g) (cmp : fits (coords f) (coords g)) :
    Enters (build f) (build g) := by
  cases f with
  | node k l e kids =>
    cases g with
    | node j m n sub =>
      rw [shape,shape] at same
      rw [coords,coords] at cmp; rw [build,build]
      apply stemOrder cmp.1
      exact baseOrder cmp.2.1 cmp.2.2.1
        (alignedKids _ _ (forestEq same) cmp.2.2.2 (fun x hx y eq fit => chartOrder x y eq fit))
termination_by sizeOf f
decreasing_by have := List.sizeOf_lt_of_mem (by assumption); simp_all; omega

#print axioms weight
#print axioms chartOrder
end NativeChartOrder
