import TreeThree.InsideTerminal

/-! Three markers for the opening and a larger marker used to separate
the codes for three competing openings. The pair allowance omits the
fixed large star of size n+4. -/
noncomputable section
namespace TreeThree.Inside
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (node project align tip tipIn chain bush up upIn upSize edge)
open GuardPair (fork forkSize)
open StarWarm (B J graft arms leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open MixOrder (Both)
open PairStart (Big row)
open MiddleSingle (Large)
open StrictSeeds (spike form)
open CombLevels (Word tree)
variable {n d : Nat} {T V W U X Y : Tree 1} {x y : Trio}

def m0 (n : Nat) := graft (n+1) (bush 3)
def m1 (n : Nat) := graft (n+1) (fork (chain 1) (chain 1))
def word (n : Nat) : Word := ⟨0,List.replicate (n+3) 0⟩
def guard (n : Nat) := graft (n+1) (tree (word n))
def Mark (n : Nat) (T : Tree 1) := E (spike n) T ∨ E (m0 n) T ∨ E (m1 n) T
def Protected (n : Nat) (x : Trio) :=
  ∃ T V, Both x (row (n+1) T V) ∧ Mark n T ∧ Mark n V
def Safe (n : Nat) (T : Tree 1) := ¬ E (B (n+1)) T ∧ ¬ Mark n T
def Clear (n : Nat) (T : Tree 1) := ¬ E (B (n+1)) T ∧ ¬ Mark n T ∧ ¬ E (guard n) T

structure Coding (n : Nat) (C : Tree 1) : Prop where
  existsCode : ∃ f : Tree 1 → Tree 1,
    (∀ T, Big (n+1) T → ¬ E C T → Clear n (f T) ∧ (f T).n ≤ 4*T.n) ∧
    (∀ T V, Big (n+1) T → ¬ E C T → Big (n+1) V → ¬ E C V → E (f T) (f V) → E T V)

theorem down {m : Nat} {f : Fin d → Tree 1} {g : Fin m → Tree 1}
    (h : d < m) (e : E (node g) (node f)) : ∃ i, E (node g) (f i) := by
  rcases project e with ⟨p,inj,_⟩|u
  · exact (not_le_of_gt h (NativeChildren.finiteInjection p (fun _ _ => @inj _ _))).elim
  exact u

theorem Safe.node {f : Fin d → Tree 1} (a : d < n+2) (h : ∀ i, Safe n (f i)) :
    Safe n (RayShape.node f) := by
  constructor
  · intro e
    obtain ⟨i,m⟩ := down (by omega : d < n+3) e
    exact (h i).1 m
  rintro (e|e|e)
  · obtain ⟨i,m⟩ := down a e
    exact (h i).2 (.inl m)
  · obtain ⟨i,m⟩ := down a e
    exact (h i).2 (.inr (.inl m))
  obtain ⟨i,m⟩ := down a e
  exact (h i).2 (.inr (.inr m))

theorem Clear.node {f : Fin d → Tree 1} (a : d < n+2) (h : ∀ i, Clear n (f i)) :
    Clear n (RayShape.node f) := by
  have v := Safe.node a (f:=f) (fun i => ⟨(h i).1,(h i).2.1⟩)
  refine ⟨v.1,v.2,fun e => ?_⟩
  obtain ⟨i,m⟩ := down a e
  exact (h i).2.2 m

theorem wordSize (n) : (tree (word n)).n = 1+2*(n+3) := by
  simp [CombLevels.cost,CombLevels.weight,word,CombLevels.forks,List.sum_replicate]

theorem markerSizes (n) :
    (spike n).n = n+5 ∧ (m0 n).n = n+6 ∧ (m1 n).n = n+7 ∧ (guard n).n = 3*n+9 := by
  simp [spike,OneSpare.twoSize,m0,m1,guard,StarWarm.price,forkSize,wordSize]
  omega

theorem Clear.small (h : ¬ E (J (n+1)) T) (e : ¬ E (B (n+1)) T) : Clear n T := by
  refine ⟨e,?_,fun m => h (ProfileTrees.law.trans (MixedWarm.extend (edge ?_)) m)⟩
  · rintro (m|m|m)
    · apply h
      apply ProfileTrees.law.trans _ m
      apply align id Function.injective_id
      intro i
      cases i using Fin.cases with
      | zero => exact ProfileTrees.law.refl _
      | succ _ => exact tipIn _
    · exact h (ProfileTrees.law.trans (MixedWarm.extend (edge (by simp))) m)
    exact h (ProfileTrees.law.trans (MixedWarm.extend (edge (by simp [forkSize]))) m)
  rw [wordSize]; omega

theorem Clear.least (hn : 5 ≤ n) : Clear n (J (n+1)) := by
  obtain ⟨a,b,c,d⟩ := markerSizes n
  refine ⟨(JointWarm.mid (by omega : 6 ≤ n+1)).2,?_,noSmall (by rw [jSize]; omega)⟩
  rintro (e|e|e) <;> exact noSmall (by rw [jSize]; omega) e

#print axioms down
#print axioms Safe.node
#print axioms Clear.node
#print axioms wordSize
#print axioms markerSizes
#print axioms Clear.small
#print axioms Clear.least
end TreeThree.Inside
end
