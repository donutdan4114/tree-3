import TreeThree.BinaryDelay
import TreeThree.BinarySplit
import TreeThree.SecondArm

/-! An arm with k leaves and one variable child. It reflects matches
and is separated from a larger star and from a stem above a star. -/
noncomputable section
namespace TreeThree.StarWarm
open TreeResearch
open ProfileTrees (E)
open RayShape (node project child tip bush up chain tipIn anyBush bushSize tipSize total)
open QuadPhase (Trio cost Match Play)
variable {k l i : Nat} {U V : Tree 1}

def arms (k : Nat) (U : Tree 1) : Fin (k+1) → Tree 1 := Fin.cons U (fun _ => tip)
def graft (k : Nat) (U : Tree 1) := node (arms k U)

theorem price (k U) : (graft k U).n = k+1+U.n := by
  simp [graft,total,arms,Fin.sum_univ_succ]
  omega

theorem reflect (e : E (graft k U) (graft k V)) : E U V := by
  have small (j) : E (arms k V j) V := by
    cases j using Fin.cases with
    | zero => exact ProfileTrees.law.refl _
    | succ j => exact tipIn _
  rcases project e with ⟨p,_,h⟩|⟨j,h⟩
  · exact ProfileTrees.law.trans (h 0) (small _)
  exact ProfileTrees.law.trans (child (arms k U) 0) (ProfileTrees.law.trans h (small _))

theorem high (k U) : E (bush (k+1)) (graft k U) := anyBush _ le_rfl

theorem more (h : k ≤ l) : E (bush k) (bush l) := anyBush _ h

theorem avoid (lt : k+1 < l) (no : ¬ E (bush l) U) : ¬ E (bush l) (graft k U) := by
  intro e
  rcases project e with ⟨p,inj,_⟩|⟨j,h⟩
  · exact (not_le_of_gt lt) (NativeChildren.finiteInjection p (fun _ _ => @inj _ _))
  cases j using Fin.cases with
  | zero => exact no h
  | succ j => exact no (ProfileTrees.law.trans h (tipIn _))

theorem noStem (ban : ¬ E (bush (k+1)) U) :
    ¬ E (up (bush (k+1))) (graft k U) := by
  have dive {j} (h : E (bush (k+1)) (arms k U j)) : False := by
    cases j using Fin.cases with
    | zero => exact ban h
    | succ _ => exact ban (ProfileTrees.law.trans h (tipIn _))
  intro e
  rcases project e with ⟨_,_,h⟩|⟨j,h⟩
  · exact dive (h 0)
  exact dive (ProfileTrees.law.trans (RayShape.upIn _) h)

theorem noLarger (ban : ¬ E (bush (k+1)) U) :
    ¬ E (bush (k+2)) (graft k U) :=
  avoid (by omega) (fun e => ban (ProfileTrees.law.trans (more (by omega)) e))

theorem starInThree : E BinaryNative.star (bush 3) := by
  apply (NativeBranches.exact ..).mp
  apply (NativeBranches.constructorLaw ..).mpr
  exact .inl ⟨rfl,id,fun _ _ e => e,fun _ => NativeComb.leafAt _⟩

theorem combLow (w : CombLevels.Word) : ¬ E (bush 3) (CombLevels.tree w) := by
  have bin := BinarySplit.binaryOfFull (T:=CombLevels.tree w) ⟨w,CombLevels.canonical _⟩
  exact fun e => (BinaryNative.binaryIff _).mp bin
    (BinaryNative.whole.mpr (ProfileTrees.law.trans starInThree e))

theorem mapped {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
    {f : α → β} {w : α → Nat} {z : β → Nat}
    (back : ∀ {u v}, S (f u) (f v) → R u v) (fee : ∀ u, z (f u) ≤ w u + i)
    {xs : List α} (ok : Legal R w k xs) (fit : k + i ≤ l) : Legal S z l (xs.map f) := by
  induction xs generalizing k l with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨(fee x).trans ((Nat.add_le_add_right ok.1 _).trans fit),?_,ih ok.2.2 (by omega)⟩
    intro y m e
    obtain ⟨u,h,rfl⟩ := List.mem_map.mp m
    exact ok.2.1 u h (back e)

theorem graftPlay {xs : List (Tree 1)} (ok : TreeLegal k xs) (fit : k+i+1 ≤ l) :
    TreeLegal l (xs.map (graft i)) :=
  mapped (f:=graft i) (i:=i+1) (fun e => reflect e)
    (fun u => by rw [price]; omega) ok (by omega)

end TreeThree.StarWarm
end
