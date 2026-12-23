import TreeThree.TrimDescent
import TreeThree.TrimProjection
import TreeThree.OpeningCeiling

/-! Project each move of the restricted recursion onto the older one.
This proves termination without an external depth parameter, a length
bound for every input code, and comparisons at the three starting codes. -/
namespace TreeThree.Trim
open TreeResearch Upper
open FriedmanOrderBridge (TREE)

def Step (q p : Code) := ∃ n s, s ∈ cuts p n ∧ s.1 = q

theorem terminates {p q : Code} (h : Thin p q) : Acc Step p := by
  induction q using Upper.wf.induction generalizing p with
  | h q ih =>
    constructor
    rintro _ ⟨n,s,m,rfl⟩
    obtain ⟨v,k,r,_⟩ := project h m
    exact ih v (R_lt (Joint.subset k)) r

theorem wf : WellFounded Step := ⟨fun p => terminates (Thin.self p)⟩

local instance : WellFoundedRelation Code := ⟨Step,wf⟩

def bound (p : Code) (n : Nat) : Nat :=
  ((cuts p n).attach.map (fun q => bound q.val.1 (n+1))).foldl max n
termination_by p
decreasing_by exact ⟨n,q.val,q.property,rfl⟩

private theorem fold_iff (xs : List Nat) (n k : Nat) :
    xs.foldl max n ≤ k ↔ n ≤ k ∧ ∀ x ∈ xs, x ≤ k := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,List.forall_mem_cons]
    constructor <;> rintro ⟨a,b⟩
    · exact ⟨by omega,by omega,b⟩
    · exact ⟨by have := b.1; omega,b.2⟩

theorem bound_le_iff {p : Code} {n k : Nat} :
    bound p n ≤ k ↔ n ≤ k ∧ ∀ s ∈ cuts p n, bound s.1 (n+1) ≤ k := by
  rw [bound.eq_def p n,fold_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h s m
    exact h _ (List.mem_map.mpr ⟨⟨s,m⟩,List.mem_attach _ _,rfl⟩)
  · intro h a m
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp m
    exact h s.val s.property

theorem base (p : Code) (n : Nat) : n ≤ bound p n :=
  (bound_le_iff.mp (Nat.le_refl (bound p n))).1

theorem step {p : Code} {n : Nat} {s : Split} (m : s ∈ cuts p n) :
    bound s.1 (n+1) ≤ bound p n :=
  (bound_le_iff.mp (Nat.le_refl (bound p n))).2 s m

theorem simulation {p q} (h : Thin p q) (n : Nat) : bound p n ≤ Joint.bound q n := by
  induction q using Upper.wf.induction generalizing p n with
  | h q ih =>
    refine bound_le_iff.mpr ⟨Joint.base _ _,?_⟩
    intro s m
    obtain ⟨v,k,r,_⟩ := project h m
    exact (ih v (R_lt (Joint.subset k)) r (n+1)).trans (Joint.step k)

theorem le (p : Code) (n : Nat) : bound p n ≤ Joint.bound p n :=
  simulation (Thin.self p) n

theorem cap {p : Code} {n k : Nat} (h : Sequence p n k) : n+k ≤ bound p n := by
  induction k generalizing p n with
  | zero => exact base p n
  | succ k ih =>
    obtain ⟨xs,ok,valid,sz⟩ := h
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨s,mem,⟨r,reflect,rep⟩,_⟩ := descent (valid x (.head _)) ok.1
      obtain ⟨ys,play,all,len,_⟩ := Upper.lift ok.2.2 reflect
        (fun y hy => rep y (valid y (.tail _ hy)) (ok.2.1 y hy))
      have tail : Sequence s.1 (n+1) k := ⟨ys,play,all,len.trans (Nat.succ.inj sz)⟩
      have := (ih tail).trans (step mem)
      omega

theorem native : TREE 3 + 1 ≤ bound three 1 := by
  rw [FriedmanOrderBridge.TREE_eq_native]
  obtain ⟨⟨xs,good,len⟩,_⟩ := StandardTree.specification 3
  obtain ⟨play,ok⟩ := encoded good
  have h := cap (p:=three) (n:=1) (k:=xs.length) ⟨_,play,ok,List.length_map _⟩
  omega

theorem pair : TREE 3 + 1 ≤ OpeningCeiling.fromBranches bound :=
  OpeningCeiling.restrictedBy (fun h => cap h)

def limit := min (bound three 1) (OpeningCeiling.fromBranches bound) - 1

theorem upper : TREE 3 ≤ limit := by
  have a := native
  have b := pair
  unfold limit
  omega

theorem comparison : limit ≤ OpeningCeiling.limit := by
  have a := le three 1
  have b := le OpeningCeiling.fork 4
  have c := le OpeningCeiling.pathCode 4
  unfold limit OpeningCeiling.limit OpeningCeiling.branch OpeningCeiling.fromBranches
  omega

def high := Bracket.last limit

theorem interval :
    Bracket.low ≤ TREEn.u 0 ∧ TREEn.u 0 ≤ high ∧ high ≤ OpeningCeiling.high := by
  have h := upper
  have m := comparison
  have c : 8 ≤ TREE 3 := Bracket.enough.trans BandTail.lower
  have below := Bracket.inverse (by omega : 7 ≤ limit) (TREEn.u 0)
  have top := (Bracket.inverse (by omega : 7 ≤ limit) high).mpr (Nat.le_refl _)
  refine ⟨Bracket.interval.1,below.mp (Bracket.formula ▸ h),?_⟩
  exact (Bracket.inverse (by omega : 7 ≤ OpeningCeiling.limit) high).mp (top.trans m)

theorem bounds :
    Bracket.score Bracket.low ≤ TREE 3 ∧ TREE 3 ≤ Bracket.score high ∧
    Bracket.score high ≤ Bracket.score OpeningCeiling.high ∧
    Bracket.score high ≤ limit ∧ limit ≤ OpeningCeiling.limit := by
  obtain ⟨_,a,b⟩ := interval
  have c : 8 ≤ limit := Bracket.enough.trans (BandTail.lower.trans upper)
  refine ⟨Bracket.bounds.2.1,?_,Bracket.mono b,?_,comparison⟩
  · rw [Bracket.formula]
    exact Bracket.mono a
  · exact (Bracket.inverse (by omega : 7 ≤ limit) high).mpr (Nat.le_refl _)

theorem packed : TREE 3 = Packed.value (Bracket.score high) := by
  apply Packed.formula
  rw [←FriedmanOrderBridge.TREE_eq_native]
  exact bounds.2.1

#print axioms wf
#print axioms simulation
#print axioms cap
#print axioms bounds
#print axioms packed
end TreeThree.Trim
