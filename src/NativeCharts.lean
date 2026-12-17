import NativeGraft
import SortedFans

/-! A canonical finite chart has one unary run and two multiplicities per
vertex of its ordered recursion tree. Its order only supplies a sufficient
matching of arbitrary native sibling sets. -/
namespace NativeCharts
open NativeBranches NativeComb CompilerMarkers

inductive Form where
  | node (run leaves edges : Nat) (kids : List Form)

def arms (leaves edges : Nat) (kids : List Mono) :=
  List.replicate leaves leaf ++ List.replicate edges SortedFans.edgeTree ++ kids

def base (leaves edges : Nat) (kids : List Mono) := graft 0 (arms leaves edges kids).get

def build : Form → Mono
  | .node k l e kids => MarkerRank.stem k (base l e (kids.map build))

def WellFormed : Form → Prop
  | .node _ l e kids => l+e+kids.length≠1 ∧ ∀ f∈kids, WellFormed f

def size : Form → Nat
  | .node _ _ _ kids => 1+(kids.map size).sum

def height : Form → Nat
  | .node _ _ _ kids => 1+(kids.map height).foldl max 0

def coords : Form → List Nat
  | .node k l e kids => [k,l,e]++kids.flatMap coords

def raise : Form → Form
  | .node k l e kids => .node (k+1) l e kids

theorem buildRaise (f : Form) : build (raise f)=MarkerRank.unary (build f) := by cases f <;> simp only [raise,build,MarkerRank.stem]
theorem wfRaise (f : Form) : WellFormed (raise f) ↔ WellFormed f := by cases f <;> simp only [raise,WellFormed]
theorem sizeRaise (f : Form) : size (raise f)=size f := by cases f <;> simp only [raise,size]
theorem heightRaise (f : Form) : height (raise f)=height f := by cases f <;> simp only [raise,height]

end NativeCharts
