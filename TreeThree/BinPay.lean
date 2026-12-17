import TreeThree.BinWarm
import TreeThree.BinBound

/-! Pruning and replay prove that a nonbinary survivor can be moved
back to the first binary turn. -/
namespace TreeThree.BinPay
open TreeResearch GlobalExchange
open BinaryFunding (binary)
open NativeAddresses (present)
open NativeBranches (real)
open BinReplay

set_option exponentiation.threshold 1200

theorem affordableAt {s : Nat} {pre rest : List (Tree 1)} {cut : Tree 1}
    (large : 2^999 ≤ s) (play : TreeLegal s (pre++cut::rest))
    (optimal : (pre++cut::rest).length=peak s (fun _ : Tree 1 => True))
    (first : ∀ T∈pre, ¬binary T) (bin : binary cut) (out : ¬CombLevels.Full cut)
    (charts : ∀ X∈rest, ¬binary X → compact (s+pre.length) X) :
    ∀ T∈rest, ¬binary T → T.n ≤ s+pre.length := by
  let h := s+pre.length
  have ample : 2^999 ≤ h := Nat.le_trans large (Nat.le_add_right ..)
  have big := OuterHistory.startBig ample
  obtain ⟨prior,post,cross⟩ := splitLegal (xs:=pre) (ys:=cut::rest) play
  intro T hT outside
  apply Nat.le_of_not_gt
  intro oversized
  obtain ⟨star⟩ := BinaryNative.whole.mp (BinBound.starIn outside)
  obtain ⟨xs,legal,len,each⟩ := MarkedPruning.reserve star h
    (by rw [OuterReserveObstruction.starSize]; omega) (Nat.le_of_lt oversized)
  have prep := DecimalExchange.join prior legal (by
    intro X hx Y hy e
    exact cross X hx T (.tail _ hT) (FinalLines.comp e (each Y hy).2.2))
  have early : ∀ X∈pre++xs, ¬binary X := by
    intro X hx
    rcases List.mem_append.mp hx with a|b
    · exact first _ a
    · intro binaryX
      exact (BinaryNative.binaryIff _).mp binaryX (BinaryNative.whole.mpr (each X b).2.1)
  rw [OuterReserveObstruction.starSize] at len
  have clock : s+(pre++xs).length=2*h-3 := by rw [List.length_append]; omega
  have sz : (present cut).nodes.length ≤ h := Nat.le_trans (NativeAddresses.size cut).le post.1
  obtain ⟨tags,widths⟩ := NativeChartTheorem.budget (v:=6*h+10) (by omega)
  obtain ⟨ys,legalY,long⟩ := BinWarm.warm (K:=K h) (D:=D h) ample sz tags widths
    (fun _ => combAvoid out _ _)
  let warm := ys.map (fun x => real (BinCode.P (present cut) (FundingTail.source x)))
  let tail := rest.map (fun X => real (code (present cut) h X))
  have valid : ∀ X ∈ rest, ok cut h X := fun X hx => ⟨post.2.1 _ hx,charts X hx⟩
  have after : TreeLegal (h+1+cost h) tail := replay out post.1 post.2.2 valid
  have enough : h+1+cost h < 2*h-3+warm.length := by
    rw [show warm.length = ys.length from List.length_map _]
    exact long
  have paid : TreeLegal (2*h-3+warm.length) tail := TreeResearch.relax after (Nat.le_of_lt enough)
  have later : TreeLegal (2*h-3) (warm++tail) := DecimalExchange.join legalY paid (by
    intro X hx Y hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨y,hY,rfl⟩ := List.mem_map.mp hy
    exact separated out (valid y hY) x)
  have late : ∀ X∈warm++tail, binary X := by
    intro X hx
    rcases List.mem_append.mp hx with a|b
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp a
      exact prepBinary (codeBinary bin) x
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp b
      exact binaryCode (codeBinary bin) h x
  rw [←clock] at later
  have better := DecimalExchange.join prep later
    (fun X hx Y hy e => early X hx (BinaryFunding.closed e (late Y hy)))
  have cap := (peakSpec s (fun _ : Tree 1 => True)).2 _ better (fun _ _ => trivial)
  have tailLen : tail.length = rest.length := List.length_map _
  simp only [List.length_append,List.length_cons,tailLen] at optimal cap clock
  omega

#print axioms affordableAt
end TreeThree.BinPay
