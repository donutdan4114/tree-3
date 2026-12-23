import TreeThree.DFourLift
import TreeThree.ECopies
import TreeThree.EJPlan
import TreeThree.EJPreludeMarker

/-! Interface for replaying a fourth-move residual inside the common
continuation avoiding both a fork and a three-vertex chain below zero. -/
namespace TreeThree.DGoal
open Small Opening OpeningHC
open OpeningFour (four)

def F := four .stem 0 1 1 1
def L := four .path 0 1 1 1
def short := four .path 1 0 1 1
def siblings := [four .path 1 1 0 1, four .path 1 1 1 0,
  four .stem 1 1 0 0, four .stem 1 1 0 1] ++ DFour.bent

def Eligible (p t : Bi) := after hit D t ∧ ¬ E p t
def Safe (t : Bi) := Eligible F t ∧ ¬ E L t

structure Works (p : Bi) (f : Nat → Bi → Bi) : Prop where
  fee : ∀ T, Eligible p T → ∀ d < 22, (f d T).n ≤ 22*T.n + 21
  grow : ∀ T, Eligible p T → ∀ d e, d < e → e < 22 → (f d T).n < (f e T).n
  reflect : ∀ S, Eligible p S → ∀ T, Eligible p T → ∀ d < 22, ∀ e < 22,
    E (f d S) (f e T) → E S T
  good : ∀ T, Eligible p T → ∀ d < 22, Safe (f d T)

theorem partition {p : Bi} : p ∈ DFour.menu ↔
    p = F ∨ p = L ∨ p = short ∨ p ∈ siblings ∨ p ∈ DFour.stars := by
  simp only [F,L,short,siblings,DFour.menu,DFour.paths,DFour.stems,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false]
  tauto

theorem memberF : F ∈ DFour.menu := partition.mpr (.inl rfl)
theorem memberL : L ∈ DFour.menu := partition.mpr (.inr (.inl rfl))

end TreeThree.DGoal
