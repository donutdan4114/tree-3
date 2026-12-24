import TreeThree.WeakTree
import TreeThree.WeakRootBase
import TreeThree.WeakCount

/-! A common three-plane game for the two losing unary openings.
The Q plane at first coordinate zero denotes a unary parent, which
allows the entire J line in the smaller case to be counted in Q. -/
namespace TreeThree.WeakQS
open TreeResearch
open NativeBranches (Enters)
open NativeComb (Mono leaf compose ident leafAt)
open CompilerMarkers (pair sizePair)
open MarkerRank (stem unary)
open BinaryBudget (BinaryCode)
open GreenStem (Run path branch pathSize)
open WeakTree


inductive Plane
  | root | q | s
  deriving DecidableEq

structure Move where
  plane : Plane
  i : Nat
  j : Nat

def valid (x : Move) := x.plane ≠ .q → x.i ≤ x.j

def cost (x : Move) : Nat :=
  (match x.plane with | .root => 1 | .q => 4 | .s => 7) + x.i + x.j

def below (x y : Move) :=
  ((x.plane = y.plane ∨ x.plane = .root) ∧ x.i ≤ y.i ∧ x.j ≤ y.j) ∨
    (x.plane = .q ∧ y.plane = .s ∧
      ((x.i ≤ y.i+2 ∧ x.j ≤ y.j) ∨ (x.i ≤ y.j+2 ∧ x.j ≤ y.i)))

def Play (t : Nat) (xs : List Move) :=
  Legal below cost t xs ∧ ∀ x ∈ xs, valid x

def arm : Nat → Mono → Mono
  | 0,X => unary X
  | i+1,X => pair (path i) X

def root (i : Nat) : Nat → Mono
  | 0 => leaf
  | j+1 => arm i (path j)

def tree (D : Nat → Mono) (x : Move) :=
  match x.plane with
  | .root => root x.i x.j
  | .q => arm x.i (D x.j)
  | .s => pair (D x.i) (D x.j)

structure Family (D : Nat → Mono) : Prop where
  size : ∀ j, (D j).nodes.length = 3+j
  mono : ∀ {i j}, i ≤ j → Enters (D i) (D j)
  height : ∀ j, Enters (path (j+1)) (D j)

variable {D : Nat → Mono} {i j k l t : Nat} {X Y : Mono} {x y : Move}

theorem armSize (i : Nat) (X : Mono) : (arm i X).nodes.length = 1+i+X.nodes.length := by
  cases i with
  | zero => exact unarySize _
  | succ i => rw [arm,sizePair,pathSize]

theorem treeSize (f : Family D) (g : valid x) : (tree D x).nodes.length = cost x := by
  obtain ⟨p,i,j⟩ := x
  cases p with
  | root =>
    have le : i ≤ j := g (by exact (by decide : Plane.root ≠ Plane.q))
    cases j with
    | zero =>
      have : i = 0 := by omega
      subst i
      rfl
    | succ j =>
      change (arm i (path j)).nodes.length = 1+i+(j+1)
      rw [armSize,pathSize]
  | q =>
    change (arm i (D j)).nodes.length = 4+i+j
    rw [armSize,f.size]
    omega
  | s =>
    change (pair (D i) (D j)).nodes.length = 7+i+j
    rw [sizePair,f.size,f.size]
    omega

theorem armMono (le : i ≤ k) (e : Enters X Y) : Enters (arm i X) (arm k Y) := by
  cases i <;> cases k
  · exact monoU e
  · exact riseR _ e
  · omega
  exact monoPair (monoPath (Nat.le_of_succ_le_succ le)) e

theorem rootMono (a : i ≤ k) (b : j ≤ l) : Enters (root i j) (root k l) := by
  cases j with
  | zero => exact leafAt _
  | succ j =>
    cases l with
    | zero => omega
    | succ l => exact armMono a (monoPath (Nat.le_of_succ_le_succ b))

theorem rootQ (f : Family D) (a : i ≤ k) (b : j ≤ l) :
    Enters (root i j) (arm k (D l)) := by
  cases j with
  | zero => exact leafAt _
  | succ j => exact armMono a (compose (monoPath (by omega : j ≤ l+1)) (f.height l))

theorem enterS (f : Family D) (a : i ≤ k+2) (b : Enters X (D l)) :
    Enters (arm i X) (pair (D k) (D l)) := by
  cases i with
  | zero => exact riseR _ b
  | succ i => exact monoPair (compose (monoPath (by omega : i ≤ k+1)) (f.height k)) b

theorem rootS (f : Family D) (a : i ≤ k) (b : j ≤ l) :
    Enters (root i j) (pair (D k) (D l)) := by
  cases j with
  | zero => exact leafAt _
  | succ j => exact enterS f (by omega) (compose (monoPath (by omega : j ≤ l+1)) (f.height l))

theorem treeMono (f : Family D) (h : below x y) : Enters (tree D x) (tree D y) := by
  unfold tree
  rcases h with ⟨r,a,b⟩|⟨p,q,r⟩
  · rcases r with eq|eq
    · rw [eq]
      cases y.plane
      · exact rootMono a b
      · exact armMono a (f.mono b)
      exact monoPair (f.mono a) (f.mono b)
    rw [eq]
    cases y.plane
    · exact rootMono a b
    · exact rootQ f a b
    exact rootS f a b
  rw [p,q]
  rcases r with ⟨a,b⟩|⟨a,b⟩
  · exact enterS f a (f.mono b)
  exact compose (enterS f a (f.mono b)) (swap _ _)

def Classified (D : Nat → Mono) (X : Mono) := ∃ x, valid x ∧ Same (tree D x) X

theorem project (f : Family D) {xs : List Mono} (ok : Run t xs)
    (all : ∀ X ∈ xs, Classified D X) : ∃ us, Play t us ∧ us.length = xs.length := by
  suffices ∃ us, Play t us ∧ us.length = xs.length ∧
      ∀ u ∈ us, ∃ X ∈ xs, Same (tree D u) X by
    obtain ⟨us,p,n,_⟩ := this
    exact ⟨us,p,n⟩
  induction xs generalizing t with
  | nil => exact ⟨[],⟨trivial,by simp⟩,rfl,by simp⟩
  | cons X xs ih =>
    obtain ⟨x,v,s⟩ := all X (.head _)
    obtain ⟨us,g,n,rep⟩ := ih ok.2.2 (fun _ m => all _ (.tail _ m))
    refine ⟨x::us,⟨⟨?_,?_,g.1⟩,?_⟩,by simp [n],?_⟩
    · rw [←treeSize f v,s.size]
      exact ok.1
    · intro y m r
      obtain ⟨Y,h,u⟩ := rep y m
      exact ok.2.1 _ h (compose s.2 (compose (treeMono f r) u.1))
    · intro y m
      rcases List.mem_cons.mp m with rfl|h
      · exact v
      exact g.2 y h
    intro y m
    rcases List.mem_cons.mp m with rfl|h
    · exact ⟨_,.head _,s⟩
    obtain ⟨Y,k,u⟩ := rep y h
    exact ⟨Y,.tail _ k,u⟩

#print axioms project
end TreeThree.WeakQS
