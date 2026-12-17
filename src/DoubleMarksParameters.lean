import DoubleMarksWitness
import MarkedWeights

/-! Exact vertex charges of expanded frames and rearrangement of the three
positive sorted counters from threshold cardinalities. -/
namespace DoubleMarksParameters
open MarkedFrame
open ControlledTriple (Triple degree below)
open NativeComb (Mono leaf)
open NativeBranches (real)
open SortedFans (edgeTree)

def values (x : Triple) (i : Fin 3) :=
  if i.val=0 then x.1 else if i.val=1 then x.2.1 else x.2.2

theorem positive {x : Triple} (s : SortedSupply.sorted x) (i : Fin 3) : 0<values x i := by
  dsimp [values]; dsimp [SortedSupply.sorted] at s; split <;> (repeat' split) <;> omega

def threshold (ks : List (Fin 3)) (p : Values) (n : Nat) := (ks.filter (fun i => decide (n≤p i))).length

theorem sortedReflection {ks : List (Fin 3)} (perm : ks.Perm [0,1,2]) {x y : Triple}
    (sx : SortedSupply.sorted x) (sy : SortedSupply.sorted y)
    (cap : ∀ k, 0<k → threshold ks (values x) k ≤ threshold ks (values y) k) : below x y := by
  have bound (k : Nat) : threshold [0,1,2] (values x) (k+1)≤threshold [0,1,2] (values y) (k+1) := by
    have b := cap (k+1) (by omega)
    unfold threshold at *
    rwa [(perm.filter _).length_eq,(perm.filter _).length_eq] at b
  have h0 := bound y.1
  have h1 := bound y.2.1
  have h2 := bound y.2.2
  dsimp [SortedSupply.sorted] at sx sy
  have discrete {k a b c : Nat} :
      threshold [0,1,2] (values (a,b,c)) k =
      (if k≤a then 1 else 0)+(if k≤b then 1 else 0)+(if k≤c then 1 else 0) := by
    by_cases x : k≤a <;> by_cases y : k≤b <;> by_cases z : k≤c <;> simp [threshold,values,x,y,z]
  rcases x with ⟨a,b,c⟩; rcases y with ⟨u,v,w⟩
  simp only [discrete] at h0 h1 h2
  dsimp only at sx sy h0 h1 h2
  change a≤u ∧ b≤v ∧ c≤w
  refine ⟨?_,?_,?_⟩
  · clear h1 h2; (repeat' split at h0) <;> omega
  · clear h0 h2; (repeat' split at h1) <;> omega
  · clear h0 h1; (repeat' split at h2) <;> omega

theorem sumAppend (xs ys : List Nat) : (xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,Nat.add_assoc]

theorem permSum {xs ys : List Nat} (p : xs.Perm ys) : xs.sum=ys.sum := by
  induction p with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b l => simp [Nat.add_left_comm]
  | trans _ _ h j => exact h.trans j

theorem baseSize (l e : Nat) (ks : List Mono) : (NativeCharts.base l e ks).nodes.length=
    1+l+2*e+(ks.map (fun s => s.nodes.length)).sum := by
  rw [NativeCharts.base,MarkerRank.sizeGraft]
  have all := MarkedWeights.totalGet (NativeCharts.arms l e ks) (fun s => s.nodes.length)
  rw [show ((List.finRange (NativeCharts.arms l e ks).length).map
    (fun i => ((NativeCharts.arms l e ks).get i).nodes.length)).sum=_ from all]
  simp [NativeCharts.arms,sumAppend,List.map_replicate,List.sum_replicate_nat,SortedFans.edgeSize,
    show leaf.nodes.length=1 from rfl,Nat.mul_comm,Nat.add_assoc]

theorem localRuns (p : Values) (r : Option (Fin 3)) : runSize p r=spacing*(r.toList.map p).sum := by
  cases r <;> simp [runSize]

theorem localFans (p : Values) (f : Fan) (ord : f.Ordered p) :
    f.leaves p+2*f.edges p=spacing*(f.marks.map p).sum := by
  cases f <;> simp [Fan.leaves,Fan.edges,Fan.marks,Fan.Ordered,spacing] at * <;> omega

theorem costEq (p : Values) (F : Frame) (ordered : F.Ordered p) :
    (model p F).nodes.length=F.fixed+spacing*(F.marks.map p).sum := by
  cases F with
  | node run fan kids =>
    rw [Frame.Ordered] at ordered
    rw [modelNode,MarkerRank.stemSize,baseSize,Frame.fixed,Frame.marks]
    have child (c : Frame) (hc : c∈kids) := costEq p c (ordered.2 _ hc)
    have forest {ls : List Frame} (h : ∀c∈ls, (model p c).nodes.length=c.fixed+spacing*(c.marks.map p).sum) :
        (ls.map (fun c => (model p c).nodes.length)).sum=
        (ls.map Frame.fixed).sum+spacing*((ls.flatMap Frame.marks).map p).sum := by
      induction ls with
      | nil => simp
      | cons c ls ih =>
        have tail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
        have first := h c (by simp)
        simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,sumAppend,Nat.mul_add]
        omega
    have total := forest child
    have runs := localRuns p run
    have fans := localFans p fan ordered.1
    simp only [List.map_map,Function.comp_def,List.map_append,sumAppend,Nat.mul_add]
    omega
termination_by sizeOf F
decreasing_by have := List.sizeOf_lt_of_mem (by assumption); simp_all; omega

theorem fits {x : Triple} {F : Frame} (small : F.fixed≤32) (perm : F.marks.Perm [0,1,2])
    (ordered : F.Ordered (values x)) : (real (model (values x) F)).n≤SortedSupply.cost x := by
  change (model _ _).nodes.length≤_
  rw [costEq _ _ ordered,permSum (perm.map (values x))]
  simp [values,SortedSupply.cost,SortedSupply.c,degree,spacing]
  omega

#print axioms sortedReflection
#print axioms fits
end DoubleMarksParameters
