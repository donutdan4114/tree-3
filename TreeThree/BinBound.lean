import TreeThree.BinHeight
import TreeThree.BinHits
import TreeThree.BinReplay

/-! An optimal prefix bounds the compressed size of every later
nonbinary tree. Unary chains and repetitions can still be unbounded. -/
namespace TreeThree.BinBound
open TreeResearch GlobalExchange StandardTree
open BinaryNative (top)
open BinaryFunding (binary)
open NativeChartBounds (degreeNative dense capacity)
open NativeChartExtraction (describe)
open BinPattern (cap triple side)
open BinReplay (compact)
open NativeBranches (real)
open NativeCharts (height)

set_option exponentiation.threshold 1200

theorem starIn {T : Tree 1} (outside : ¬binary T) :
    Below (top BinaryNative.star) (top T) :=
  Classical.byContradiction (fun e => outside ((BinaryNative.binaryIff _).mpr e))

theorem bound {s : Nat} {pre rest : List (Tree 1)} {cut : Tree 1}
    (play : TreeLegal s (pre++cut::rest))
    (optimal : (pre++cut::rest).length=peak s (fun _ : Tree 1 => True))
    (first : ∀ T∈pre, ¬binary T) (bin : binary cut) (large : 2^999 ≤ s)
    (T : Tree 1) (hT : T ∈ rest) (outsider : ¬binary T) : compact (s+pre.length) T := by
  let h := s+pre.length
  let d := 3*h+2
  let v := 6*h+10
  obtain ⟨⟨C,hC,ci⟩,⟨R,hR,ri⟩⟩ := BinaryFunding.bothHits play optimal first bin
    (Nat.le_trans large (Nat.le_add_right ..))
  obtain ⟨prior,_,cross⟩ := splitLegal (xs:=pre) (ys:=cut::rest) play
  have avoid (X : Tree 1) (hx : X ∈ pre) : ¬Below (top X) (top T) :=
    fun e => cross _ hx _ (.tail _ hT) (BinaryNative.whole.mp e)
  have size (X : Tree 1) (hx : X ∈ pre) : X.n ≤ v :=
    Nat.le_trans (GlobalDimension.paid prior X hx) (show h ≤ 6*h+10 by omega)
  have degree := degreeNative (top T) (size C hC) (size R hR) ci ri (avoid C hC) (avoid R hR)
  have banned (Q) (hq : Q ∈ [cap d, triple (dense d), side (dense d)]) :
      ¬Below (top (real Q)) (top T) := by
    obtain ⟨X,hx,e⟩ := BinHits.hit play optimal first bin large Q hq
    exact fun cmp => avoid X hx (NativeGraft.comp (BinaryNative.whole.mpr e) cmp)
  have depth : height (describe (top T)) ≤ v+1 := by
    apply Nat.le_of_not_gt
    intro high
    have many : 2*d+1 < height (describe (top T)) := by
      unfold v at high
      unfold d
      omega
    rcases BinHeight.denseStar _ d many (starIn outsider) with a|b|c
    · exact banned _ (.head _) a
    · exact banned _ (.tail _ (.head _)) b
    · exact banned _ (.tail _ (.tail _ (.head _))) c
  exact capacity (describe (top T)) degree depth

#print axioms bound
end TreeThree.BinBound
