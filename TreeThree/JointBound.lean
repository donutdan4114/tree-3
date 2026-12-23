import TreeThree.JointDescent
import TreeThree.UpperGame

/-!
The residuals share one budget across all parts of a forbidden move.
Since each cut was also available under the separate budgets, the old
well-founded order still applies and the endpoint cannot increase.
-/
namespace TreeThree.Joint
open TreeResearch Upper

local instance : WellFoundedRelation Code := ⟨Upper.Lt,Upper.wf⟩

/-- First unused turn, maximized over the jointly affordable cuts. -/
def bound (p : Code) (n : Nat) : Nat :=
  ((cuts p n).attach.map (fun q => bound q.val (n+1))).foldl max n
termination_by p
decreasing_by exact R_lt (subset q.property)

private theorem fold_iff (xs : List Nat) (n k : Nat) :
    xs.foldl max n ≤ k ↔ n ≤ k ∧ ∀ x ∈ xs, x ≤ k := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,List.forall_mem_cons]
    constructor <;> rintro ⟨a,b⟩
    · exact ⟨by omega, by omega, b⟩
    · exact ⟨by have := b.1; omega,b.2⟩

theorem bound_le_iff {p : Code} {n k : Nat} :
    bound p n ≤ k ↔ n ≤ k ∧ ∀ q ∈ cuts p n, bound q (n+1) ≤ k := by
  rw [bound.eq_def p n,fold_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h q m
    exact h _ (List.mem_map.mpr ⟨⟨q,m⟩,List.mem_attach _ _,rfl⟩)
  · intro h a m
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp m
    exact h q.val q.property

theorem base (p : Code) (n : Nat) : n ≤ bound p n :=
  (bound_le_iff.mp (Nat.le_refl (bound p n))).1

theorem step {p q : Code} {n : Nat} (mem : q ∈ cuts p n) :
    bound q (n+1) ≤ bound p n :=
  (bound_le_iff.mp (Nat.le_refl (bound p n))).2 q mem

theorem le (p : Code) (n : Nat) : bound p n ≤ Upper.B p n := by
  induction p using Upper.wf.induction generalizing n with
  | h p ih =>
    refine bound_le_iff.mpr ⟨B_base p n,?_⟩
    intro q mem
    have old := subset mem
    exact Nat.le_trans (ih q (R_lt old) (n+1)) (B_step old)

private theorem remove {p : Code} {n k : Nat} (h : Sequence p n (k+1)) :
    ∃ q ∈ cuts p n, Sequence q (n+1) k := by
  obtain ⟨xs,ok,valid,sz⟩ := h
  cases xs with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨q,mem,r,reflect,rep⟩ := descent (valid x (.head _)) ok.1
    obtain ⟨ys,play,all,len,_⟩ := Upper.lift ok.2.2 reflect
      (fun y hy => rep y (valid y (.tail _ hy)) (ok.2.1 y hy))
    exact ⟨q,mem,ys,play,all,len.trans (Nat.succ.inj sz)⟩

theorem cap {p : Code} {n k : Nat} (h : Upper.Sequence p n k) : n+k ≤ bound p n := by
  induction k generalizing p n with
  | zero => exact base p n
  | succ k ih =>
    obtain ⟨q,mem,next⟩ := remove h
    have := Nat.le_trans (ih next) (step mem)
    omega

private def voidTree : Code := .tree .empty []

private theorem one : cuts U 1 = [voidTree] := by
  unfold U
  rw [cuts]
  have zero (f : Nat → List Code) : pool f 0 = [[]] := by rw [pool]
  rw [show List.range (0+1) = [0] from rfl,List.flatMap_cons,zero]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [roots,cuts]
  rfl

private theorem pair :
    cuts (.prod U U) 2 = [.sum (.prod voidTree U) (.prod U voidTree)] := by
  have none : cuts U 0 = [] := by unfold U; rw [cuts]
  rw [cuts]
  change (cuts U 0).flatMap _ ++ ((cuts U 1).flatMap _ ++ ((cuts U 2).flatMap _ ++ [])) = _
  rw [none,one]
  simp [none,one]

private theorem blocked : R voidTree 3 = [] := by
  have emp : R .empty 2 = [] := by rw [R]
  unfold voidTree
  rw [R]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q h
  obtain ⟨vs,_,m⟩ := List.mem_flatMap.mp h
  change q ∈ (R .empty 2).map (fun c => Code.tree c (fill .empty [] vs)) ++ [] at m
  simp [emp] at m

private theorem second : 4 ≤ B (.prod U U) 2 := by
  let z := Code.tree .empty (fill .unit [] [voidTree])
  have leaf (n : Nat) : voidTree ∈ R U (n+1) :=
    mem_treeStar (vs:=[]) (mem_unit n) (Nat.zero_le _) (by simp)
  have first : z ∈ R U 2 :=
    mem_treeStar (vs:=[voidTree]) (mem_unit 1) (by decide) (by simpa using leaf 0)
  have label := mem_sumRight (a:=Code.empty) (mem_prod (mem_unit 2)
    (mem_bag (a:=voidTree) (n:=2) (vs:=[]) (by decide) (by simp)))
  have next := mem_treeSlot (a:=Code.empty) (lo:=[]) (hi:=[]) (vs:=[])
    label (by decide) rfl (by simp)
  have later := mem_sumLeft (b:=.prod U z) (mem_prod next (leaf 2))
  exact Nat.le_trans (B_base _ 4) (Nat.le_trans (B_step later) (B_step (mem_prod first first)))

/-- A pair of unlabelled trees at budget two must be a pair of leaves.
The joint endpoint is attained. Separate budgets allow an extra step
by charging two vertices to each component of the first pair. -/
theorem pairExample :
    Sequence (.prod U U) 2 1 ∧ bound (.prod U U) 2 = 3 ∧ 4 ≤ B (.prod U U) 2 := by
  have play : Sequence (.prod U U) 2 1 := by
    let x := Raw.node none .unit []
    have ok : Valid U x := .node (.inl rfl) .unit (by simp)
    exact ⟨[.pair x x],⟨by simp [cost,x],by simp,trivial⟩,by simpa using Valid.pair ok ok,rfl⟩
  refine ⟨play,Nat.le_antisymm ?_ (cap play),second⟩
  refine bound_le_iff.mpr ⟨by decide,?_⟩
  intro q mem
  rw [pair,List.mem_singleton] at mem
  subst q
  apply Nat.le_trans (le _ 3)
  refine B_le_iff.mpr ⟨Nat.le_refl _,?_⟩
  intro p h
  rw [R,R,R,blocked] at h
  simp at h

theorem strict : bound (.prod U U) 2 < Upper.B (.prod U U) 2 := by
  obtain ⟨_,eq,low⟩ := pairExample
  omega

#print axioms le
#print axioms cap
#print axioms strict
end TreeThree.Joint
