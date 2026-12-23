import TreeThree.Phase
import TreeThree.BinarySplit
import TreeThree.Plant
import TreeThree.Fixed

/-! Forced cuts in the unrestricted one-colour game. The endpoints are
first unused turns, so the length of each block is their difference. -/
namespace TreeThree.Phase
open TreeResearch StandardTree GlobalExchange
open BinarySplit (high low v)
open BinaryFunding (binary)
open OuterAbsorption (Noncomb)
open BinaryNative (top whole)
open NativeBranches (real)
open MultiOrder (W)
open CombLevels
open FinalLines (comp)
open OuterReserveObstruction (forkEdges)

set_option exponentiation.threshold 1200

private theorem reflexive (xs : List Nat) : CombReplay.fits xs xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih => exact ⟨Nat.le_refl _,ih⟩

/-- Increase the initial unary run of a comb, preserving the fork count. -/
theorem combGrow {x : Tree 1} {w : Word} (rep : Represents x w) :
    ∃ y z, Represents y z ∧ forks z = forks w ∧ y.n = x.n+1 ∧ Nonempty (Embedding x y) := by
  let z : Word := ⟨w.initial+1,w.runs⟩
  refine ⟨tree z,z,canonical z,rfl,?_,comp rep.2.1 ((coordOrder (s:=w) (t:=z) rfl).mpr ?_)⟩
  · rw [cost,rep.1]
    simp only [weight,z,forks]
    omega
  exact ⟨Nat.le_succ _,reflexive _⟩

theorem combExtends : Extends Full := by
  rintro x ⟨w,rep⟩
  obtain ⟨y,z,h,_,e,f⟩ := combGrow rep
  exact ⟨y,⟨z,h⟩,e,f⟩

theorem layerExtends (m : Nat) : Extends (Fixed.layer m) := by
  rintro x ⟨w,rep,fw⟩
  obtain ⟨y,z,h,k,e,f⟩ := combGrow rep
  exact ⟨y,⟨z,h,k.trans fw⟩,e,f⟩

theorem highExtends : Extends high := by
  intro x h
  exact ⟨Plant.grow 0 x,fun b => h (BinaryFunding.closed ⟨Plant.enter 0 x⟩ b),rfl,⟨Plant.enter 0 x⟩⟩

private theorem binaryOfCode {x : NativeComb.Mono} (h : BinaryBudget.BinaryCode x) :
    binary (real x) :=
  (BinaryNative.binaryIff _).mpr (fun e => h ((NativeBranches.exact ..).mpr (whole.mp e)))

theorem lowExtends : Extends low := by
  rintro x ⟨b,no⟩
  let a := NativeCharts.build (NativeChartExtraction.describe (top x))
  have size : a.nodes.length = x.n :=
    (NativeChartExtraction.nodeCount (top x)).trans (NativeChildren.full _)
  obtain ⟨toA,back⟩ := (NativeChartExtraction.describes (top x)).1
  have bin : BinaryBudget.BinaryCode a := fun hit =>
    (BinaryNative.binaryIff _).mp b
      (NativeGraft.comp (whole.mpr ((NativeBranches.exact ..).mp hit)) back)
  have enter : Nonempty (Embedding x (real (MarkerRank.stem 1 a))) :=
    comp (whole.mp toA) ((NativeBranches.exact ..).mp (MarkerRank.intoStem 1 a))
  refine ⟨_,⟨binaryOfCode (BinaryBudget.binaryStem 1 bin),
    fun yes => no (OuterReserveIdeal.downward _ _ enter yes)⟩,?_,enter⟩
  change (MarkerRank.stem 1 a).nodes.length = _
  rw [MarkerRank.stemSize,size,Nat.add_comm]

private theorem highWitness : high BinaryNative.star :=
  fun h => (BinaryNative.binaryIff _).mp h (NativeGraft.identity _)

private theorem lowWitness : low forkEdges :=
  ⟨binaryOfCode (BinaryBudget.binaryPair (BinaryBudget.binaryStem 1 BinaryBudget.binaryLeaf)
    (BinaryBudget.binaryStem 1 BinaryBudget.binaryLeaf)),
    fun h => (OuterReserveObstruction.fullClean h).2 (NativeGraft.identity _)⟩

variable {s : Nat} {xs : List (Tree 1)}

theorem noncomb (big : 2^999 ≤ s) (opt : Best s (fun _ => True) xs) :
    ∃ pre tail, xs = pre ++ tail ∧ Best s Noncomb pre ∧ Best (s + peak s Noncomb) Full tail := by
  apply cut OuterReserveIdeal.downward (GlobalComb.affordable s big) _ _ combExtends opt
  · funext x
    exact propext ⟨And.right,fun h => ⟨trivial,h⟩⟩
  funext x
  exact propext ⟨And.right,fun h => ⟨trivial,h⟩⟩

theorem nonbinary (big : 2^999 ≤ s) (opt : Best s Noncomb xs) :
    ∃ pre tail, xs = pre ++ tail ∧ Best s high pre ∧ Best (s + peak s high) low tail := by
  apply cut (fun _ _ => BinaryFunding.closed) (BinarySplit.affordableNoncomb s big) _ _
    lowExtends opt
  · funext x
    exact propext ⟨And.right,fun h => ⟨fun f => h (BinarySplit.binaryOfFull f),h⟩⟩
  funext x
  exact propext ⟨fun h => ⟨h.2,h.1⟩,fun h => ⟨h.2,h.1⟩⟩

/-- Each of these three consecutive blocks occurs, starts with a full-size
tree and has its own maximal length, in *every* optimum. -/
theorem mono (big : 2^999 ≤ s) (opt : Best s (fun _ => True) xs) :
    ∃ a b c, xs = a ++ b ++ c ∧ Block s high a ∧ Block (s + peak s high) low b ∧
      Block (s + peak s Noncomb) Full c ∧ s + a.length + b.length = s + peak s Noncomb := by
  obtain ⟨ab,c,rfl,front,tail⟩ := noncomb big opt
  obtain ⟨a,b,rfl,left,right⟩ := nonbinary big front
  have cap := OuterHistory.startBig big
  have le := front.2.2
  rw [List.length_append] at le
  refine ⟨a,b,c,rfl,block highExtends left highWitness ?_,
    block lowExtends right lowWitness ?_,block combExtends tail ⟨_,canonical ⟨0,[]⟩⟩ ?_,by omega⟩
  · change 4 ≤ s
    omega
  · change 5 ≤ _
    omega
  rw [cost]
  change 1 ≤ _
  omega

/-- In particular the breaks are exactly v and u in the one-colour suffix
starting on turn W. -/
theorem boundaries {r : Nat} (opt : Best (W r) (fun _ => True) xs) :
    ∃ a b c, xs = a ++ b ++ c ∧ Block (W r) high a ∧ Block (v r) low b ∧
      Block (TREEn.u r) Full c ∧ W r + a.length = v r ∧ v r + b.length = TREEn.u r := by
  have big : 2^999 ≤ W r :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 999≤1000))
      (Nat.le_trans OuterHistory.funded (MultiOrder.funded r))
  obtain ⟨a,b,c,e,f,g,h,k⟩ := mono big opt
  refine ⟨a,b,c,e,f,g,h,?_,?_⟩
  · rw [f.1.2.2]; rfl
  rw [f.1.2.2] at k; exact k

#print axioms mono
#print axioms boundaries
end TreeThree.Phase
