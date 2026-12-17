import TreeThree.BinFamilies
import TreeThree.BinSaturation

/-! Three tests that every optimal history must hit before its first binary tree. -/
namespace TreeThree.BinHits
open TreeResearch GlobalExchange
open NativeComb (Mono)
open NativeBranches (real)
open ControlledTriple (Triple)
open BinFamilies BinPattern BinSaturation
open NativeChartBounds (dense)
open OuterReserveSaturation (Dom)

set_option exponentiation.threshold 1200

theorem familyHit {s : Nat} {pre rest : List (Tree 1)} {P : Tree 1}
    (play : TreeLegal s (pre++P::rest))
    (optimal : (pre++P::rest).length=peak s (fun _ : Tree 1 => True))
    (first : ∀ T∈pre, ¬BinaryFunding.binary T) (bin : BinaryFunding.binary P)
    (large : 2^999 ≤ s) {f : Nat → Nat → Nat → Mono} (family : Family f)
    {Q : Mono} (dom : ∀ a b c, Dom (s+pre.length) (f a b c) Q) :
    ∃ T ∈ pre, FinalLines.E T (real Q) := by
  apply Classical.byContradiction
  intro no
  let encode (x : Triple) := real (f x.1 x.2.1 x.2.2)
  obtain ⟨xs,ok,clock,_⟩ := SortedSupply.schedule (s+pre.length) (by omega)
  have warm : TreeLegal (s+pre.length) (xs.map encode) := by
    apply TreeResearch.transfer encode _ _ ok
    · intro x y e
      exact family.reflect ((NativeBranches.exact ..).mpr e)
    · intro x
      change (f x.1 x.2.1 x.2.2).nodes.length ≤ _
      apply Nat.le_trans (family.size ..)
      dsimp [SortedSupply.cost,SortedSupply.c,ControlledTriple.degree]
      omega
  have prior : TreeLegal s pre := (splitLegal (xs:=pre) (ys:=P::rest) play).1
  have competitor := DecimalExchange.join prior warm (by
    intro T hT U hU e
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hU
    apply no
    refine ⟨T,hT,BinaryNative.whole.mp ?_⟩
    exact dom x.1 x.2.1 x.2.2 (BinaryNative.top T)
      (by rw [NativeChildren.full]; exact GlobalDimension.paid prior T hT) (BinaryNative.whole.mpr e))
  have base : 64 ≤ s+pre.length := by omega
  have cap := BinaryFunding.excludes play optimal first bin base competitor (by
    intro U hU b
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hU
    exact (BinaryNative.binaryIff _).mp b (BinaryNative.whole.mpr
      ((NativeBranches.exact ..).mp (family.contains x.1 x.2.1 x.2.2))))
  have paid := BinaryFunding.supplyPays base
  rw [List.length_map] at cap
  omega

theorem hit {s : Nat} {pre rest : List (Tree 1)} {P : Tree 1}
    (play : TreeLegal s (pre++P::rest))
    (optimal : (pre++P::rest).length=peak s (fun _ : Tree 1 => True))
    (first : ∀ T∈pre, ¬BinaryFunding.binary T) (bin : BinaryFunding.binary P)
    (large : 2^999 ≤ s) :
    let d := 3*(s+pre.length)+2
    ∀ Q ∈ [BinPattern.cap d, BinPattern.triple (dense d), BinPattern.side (dense d)],
      ∃ T ∈ pre, FinalLines.E T (real Q) := by
  intro d Q hQ
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hQ
  rcases hQ with rfl|rfl|rfl
  · exact familyHit play optimal first bin large crownedFamily (capped _)
  · apply familyHit play optimal first bin large tripleFamily
    intro a b c
    rw [comb,BinSaturation.spine]
    exact tripleCore _ _ _ _
  · apply familyHit play optimal first bin large sideFamily
    intro a b c
    rw [comb,BinSaturation.spine]
    exact sideCore _ _ _ _

end TreeThree.BinHits

