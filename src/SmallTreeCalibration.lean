import NativeChartExtraction
import OpeningEquivalence
namespace SmallTreeCalibration
open TreeResearch StandardTree GlobalExchange
open NativeBranches (real)
open NativeComb (leaf)
open BinaryNative (top whole)
open NativeChartExtraction (leafIso edgeIso)
open SortedFans (edgeTree)
theorem containsLeaf (T : Tree 1) : Nonempty (Embedding (real leaf) T) := whole.mp (ChartBranches.leafIn (top _))

theorem containsEdge (T : Tree 1) (big : 2≤T.n) : Nonempty (Embedding (real edgeTree) T) := by
  apply whole.mp (ChartBranches.edgesIn (top T) ?_)
  apply Nat.zero_lt_of_ne_zero; intro empty
  have ne := List.length_eq_zero_iff.mp empty
  have eq := NativeChildren.split (top T)
  rw [ne,NativeChildren.full] at eq
  simp at eq; omega

theorem smallOne {T : Tree 1} (size : T.n=1) : Nonempty (Embedding T (real leaf)) :=
  whole.mp (leafIso _ (by rw [NativeChildren.full,size])).1
theorem two {T : Tree 1} (size : T.n=2) : Nonempty (Embedding T (real edgeTree)) :=
  whole.mp (edgeIso _ (by rw [NativeChildren.full,size])).1

theorem upper (xs : List (Tree 1)) (play : TreeLegal 2 xs) : xs.length≤2 := by
  cases xs with
  | nil => simp
  | cons S xs =>
    cases xs with
    | nil => simp
    | cons T xs =>
      cases xs with
      | nil => simp
      | cons U xs =>
        have fee := play.1
        have pos := S.nonempty
        have apart := play.2.1 T List.mem_cons_self
        have late := play.2.2.2.1 U List.mem_cons_self
        have compose {a b c : Tree 1} (x : Nonempty (Embedding a b)) (y : Nonempty (Embedding b c)) :
            Nonempty (Embedding a c) := by obtain ⟨f⟩ := x; obtain ⟨g⟩ := y; exact ⟨g.comp f⟩
        by_cases one : S.n=1
        · exact (apart (compose (smallOne one) (containsLeaf T))).elim
        · have tSmall : T.n=1 := by
            have p := T.nonempty
            apply Classical.byContradiction; intro no
            exact apart (compose (two (by omega)) (containsEdge T (by omega)))
          exact (late (compose (smallOne tSmall) (containsLeaf U))).elim

theorem TREE_two : StandardTree.TREE 2=3 := by
  rw [OpeningEquivalence.exactOpening 1]
  obtain ⟨⟨xs,ok,_,n⟩,cap⟩ := peakSpec 2 (fun _ : Tree 1 => True)
  have ub := upper xs ok
  have play : TreeLegal 2 [real edgeTree,real leaf] := by
    refine ⟨by decide,?_,by decide,by simp,True.intro⟩
    intro S hs ⟨f⟩
    obtain rfl := List.mem_singleton.mp hs
    have e := NativeChildren.finiteInjection f.f (fun _ _ h => f.inj h)
    exact (by decide : ¬(2≤1)) e
  have lb := cap _ play (fun _ _ => trivial)
  simp only [List.length_cons,List.length_nil] at lb
  omega
#print axioms TREE_two
end SmallTreeCalibration
