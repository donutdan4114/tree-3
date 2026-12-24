import TreeThree.MiddleLength

/-! Put T and a fixed two-vertex path under a root with n extra tips.
Any embedding between these shapes reflects the varying child as long
as the target variable can accommodate the fixed path. -/
noncomputable section
namespace TreeThree.OneSpare
open TreeResearch
open ProfileTrees (E)
open RayShape (node child project align total tip tipSize tipIn chain chainSize bush bushSize
  up upIn upSize edge)
open StarWarm (A B J graft arms noSmall smallNo leaves high)
open MarkedCut (mid)
open UnaryWarm (jSize)

variable {k n : Nat} {T V : Tree 1}

def sons (n : Nat) (T : Tree 1) : Fin (n+2) → Tree 1 :=
  Fin.cons T (arms n (chain 1))

def two (n : Nat) (T : Tree 1) := node (sons n T)

theorem twoSize (n T) : (two n T).n = n+3+T.n := by
  simp [two,sons,total,arms,Fin.sum_univ_succ]
  omega

theorem twoBack (a : 2 ≤ V.n) (e : E (two n T) (two n V)) : E T V := by
  have small (j) : E (sons n V j) V := by
    cases j using Fin.cases with
    | zero => exact ProfileTrees.law.refl _
    | succ j =>
      cases j using Fin.cases with
      | zero => exact edge a
      | succ _ => exact tipIn _
  rcases project e with ⟨f,_,l⟩|⟨j,g⟩
  · exact ProfileTrees.law.trans (l 0) (small _)
  exact ProfileTrees.law.trans (child (sons n T) 0)
    (ProfileTrees.law.trans g (small _))

theorem smallSon (h : T.n ≤ 4) (i : Fin (n+2)) : (sons n T i).n ≤ 4 := by
  cases i using Fin.cases with
  | zero => exact h
  | succ j =>
    cases j using Fin.cases with
    | zero => change (chain 1).n ≤ 4; rw [chainSize]; decide
    | succ _ => change tip.n ≤ 4; rw [tipSize]; decide

theorem twoMid (hn : 5 ≤ n) (a : 2 ≤ T.n) (h : T.n ≤ 4) :
    mid (n+1) (two n T) := by
  constructor
  · apply align id Function.injective_id
    intro i
    cases i using Fin.cases with
    | zero => exact edge a
    | succ _ => exact tipIn _
  intro e
  rcases project e with ⟨f,inj,_⟩|⟨j,g⟩
  · have lt : n+3 ≤ n+2 := NativeChildren.finiteInjection f (fun _ _ => @inj _ _)
    omega
  exact smallNo (by have := smallSon h j; omega) g

theorem noUnary (hn : 5 ≤ n) (h : T.n ≤ 4) : ¬ E (up (J (n+1))) (two n T) := by
  have small (i) : ¬ E (J (n+1)) (sons n T i) :=
    noSmall (by rw [jSize]; have := smallSon h i; omega)
  intro e
  rcases project e with ⟨_,_,m⟩|⟨i,g⟩
  · exact small _ (m 0)
  exact small i (ProfileTrees.law.trans (upIn _) g)

theorem noTwo (a : 2 ≤ T.n) (miss : ¬ E (A (n+1)) V) :
    ¬ E (two n T) (graft (n+1) V) := by
  intro e
  rcases project e with ⟨f,inj,h⟩|⟨j,g⟩
  · have only {U : Tree 1} (big : 2 ≤ U.n) {i : Fin (n+2)}
        (hit : E U (arms (n+1) V i)) : i = 0 := by
      cases i using Fin.cases with
      | zero => rfl
      | succ _ => exact (noSmall (by rw [tipSize]; omega : tip.n < U.n) hit).elim
    have l := only a (h 0)
    have r := only (by rw [chainSize] : 2 ≤ (chain 1).n) (h (Fin.succ (0 : Fin (n+1))))
    exact Fin.succ_ne_zero _ (inj (r.trans l.symm))
  have l := ProfileTrees.law.trans (RayShape.anyBush (sons n T) le_rfl) g
  cases j using Fin.cases with
  | zero => exact miss l
  | succ _ => exact miss (ProfileTrees.law.trans l (tipIn _))

theorem graftMid (a : 2 ≤ V.n) (miss : ¬ E (A k) V) : mid k (graft k V) :=
  ⟨MixedWarm.extend (edge a),StarWarm.noLarger miss⟩

theorem noUnaryGraft (miss : ¬ E (A k) V) : ¬ E (up (J k)) (graft k V) :=
  fun e => StarWarm.noStem miss
    (ProfileTrees.law.trans (RayShape.extend (high k (chain 1))) e)

#print axioms twoSize
#print axioms twoBack
#print axioms smallSon
#print axioms twoMid
#print axioms noUnary
#print axioms noTwo
#print axioms graftMid
#print axioms noUnaryGraft
end TreeThree.OneSpare
end
