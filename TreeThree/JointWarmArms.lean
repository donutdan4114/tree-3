import TreeThree.JointBase
import TreeThree.WordObstruction

/-! After the first two moves, use a fixed elongated arm,
a second arm containing it, and a strictly enlarged upper arm
that still misses the elongation. -/
noncomputable section
namespace TreeThree.JointWarm
open TreeResearch
open ProfileTrees (E)
open RayShape (bush bushSize tip tipSize up upSize upIn project)
open StarWarm (A B J opening leaves fitsA high graft price noLarger more noSmall mapped)
open UnaryWarm (aSize bSize jSize cost3)
open QuadPhase (Trio Play cost Match)
open TrioMore (Three)
variable {k s : Nat} {T U V W W' : Tree 1} {x : Trio}

def Upper (k : Nat) (W : Tree 1) :=
  E (B k) W ∧ (B k).n < W.n ∧ ¬ E (J k) W

def Middle (k : Nat) (T : Tree 1) := E (J k) T ∧ ¬ E (B k) T

def larger (k : Nat) := bush (k+3)
def side (k : Nat) := graft 1 (B k)
def row (k : Nat) (T W : Tree 1) : Trio := ![J k,T,W]

theorem mid (hk : 6 ≤ k) : Middle k (J k) :=
  ⟨ProfileTrees.law.refl _, (MixedWarm.kitX hk).bn⟩

theorem Middle.raise (hk : 6 ≤ k) (h : Middle k T) : Middle k (up T) :=
  ⟨ProfileTrees.law.trans h.1 (upIn _),
    fun e => h.2 (SecondLift.branchDive (by omega : 2 ≤ k+2) e)⟩

theorem Upper.raise (hk : 6 ≤ k) (h : Upper k W) : Upper k (up W) :=
  ⟨ProfileTrees.law.trans h.1 (upIn _),by rw [upSize]; have := h.2.1; omega,
    fun e => h.2.2 (SecondLift.branchDive (by omega : 2 ≤ k+1) e)⟩

theorem above (hk : 6 ≤ k) : Upper k (up (B k)) := by
  refine ⟨upIn _,by rw [upSize]; omega,?_⟩
  exact fun e => WordObstruction.starMiss (by omega : 3 ≤ k+1) (k+2)
    (SecondLift.branchDive (by omega : 2 ≤ k+1) e)

theorem fresh (hk : 6 ≤ k) : Upper k (larger k) :=
  ⟨more (by omega), by rw [larger,bushSize,bSize]; omega,
    WordObstruction.starMiss (by omega : 3 ≤ k+1) _⟩

theorem extra (hk : 6 ≤ k) : Upper k (side k) := by
  refine ⟨UnaryWarm.intoGraft _ _,by rw [side,price]; omega,?_⟩
  intro h
  rcases project h with ⟨p,inj,_⟩|⟨i,e⟩
  · have l : k+1 ≤ 2 := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
    omega
  rcases (by decide : ∀ i : Fin 2, i=0 ∨ i=1) i with rfl|rfl
  · exact WordObstruction.starMiss (by omega : 3 ≤ k+1) (k+2) e
  exact noSmall (by change tip.n < (J k).n; rw [tipSize,jSize]; omega) e

theorem one (hk : 6 ≤ k) (v : Middle k V) (w : Upper k W) :
    Slot.HighOne k (row k V W) := by
  refine ⟨?_,(mid hk).2,v.2,w.1⟩
  intro i
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact high _ _
  · exact ProfileTrees.law.trans (high _ _) v.1
  exact ProfileTrees.law.trans (fitsA _) w.1

theorem good (hk : 6 ≤ k) (v : Middle k V) (w : Upper k W) :
    Good k (row k V W) := by
  refine ⟨(one hk v w).1,.inr ⟨?_,.inr ⟨2,w.1,w.2.1⟩⟩⟩
  intro i
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact .inr (ProfileTrees.law.refl _)
  · exact .inr v.1
  exact .inl w.1

theorem back (hk : 6 ≤ k) (t : Middle k T) (w : Upper k W)
    (v : Middle k V) (z : Upper k W') (e : Match (row k T W) (row k V W')) :
    E T V ∧ E W W' := by
  obtain ⟨u,h⟩ := (one hk t w).project (one hk v z) e
  refine ⟨?_,u⟩
  rcases h with h|h
  · exact h.2
  exact ProfileTrees.law.trans h.2 h.1

#print axioms mid
#print axioms Middle.raise
#print axioms Upper.raise
#print axioms above
#print axioms fresh
#print axioms extra
#print axioms one
#print axioms good
#print axioms back
end TreeThree.JointWarm
end
