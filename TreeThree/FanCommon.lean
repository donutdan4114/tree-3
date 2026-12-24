import TreeThree.FanNative
import TreeThree.FanChart

/-! Classes, size estimates and the chart bound used in the two exchanges. -/
noncomputable section
namespace TreeThree.FanCut
open TreeResearch GlobalExchange
open ProfileTrees (E)
open NativeComb (Mono leaf ident compose leafAt push)
open NativeBranches (graft real Enters constructorLaw)
open NativeAddresses (present)
open CompilerMarkers (marker pair pairKids enterChild embSize)
open MarkerRank (stem unary)
open BinSaturation (packed)
variable {n m d j k h : Nat} {S T U V : Mono} {f : Fin m → Mono}

def classAt (d j : Nat) (T : Tree 1) := Low d j (present T) ∧ Enters (D d 1) (present T)

def below (d j : Nat) (T : Tree 1) := ¬ Enters (D d j) (present T)

def ChartBound (d j s : Nat) : Prop :=
  ∀ (pre : List (Tree 1)) (y : Tree 1) (rest : List (Tree 1)),
    TreeLegal s (pre++y::rest) → StandardTree.Permit (classAt d j) (pre++y::rest) →
    (pre++y::rest).length=peak s (classAt d j) → (∀ x∈pre, ¬below d j x) → below d j y →
    ∀ x∈rest, ¬below d j x → BinReplay.compact (s+pre.length) (real (present x))

theorem dMono {i : Nat} (le : i ≤ j) : Enters (D d i) (D d j) := by
  refine (constructorLaw ..).mpr (.inl ⟨rfl,id,fun _ _ h => h,?_⟩)
  intro a
  simp only [arms,id]
  split
  · exact ident _
  split
  · rw [if_pos (by omega)]; exact ident _
  exact leafAt _

theorem price (f : Fin m → Mono) :
    (graft 0 f).nodes.length = 1+∑ i, (f i).nodes.length := by
  rw [MarkerRank.sizeGraft,List.finRange,List.map_ofFn,List.sum_ofFn]; rfl

theorem dSize (d j : Nat) : (D d j).nodes.length ≤ 1+2*d := by
  rw [D,crown,price]
  have a : ∑ i, (arms d j edge i).nodes.length ≤ ∑ _i : Fin d, 2 := by
    apply Finset.sum_le_sum
    intro i _
    unfold arms
    split
    · exact le_rfl
    split
    · exact le_rfl
    exact (by decide : 1 ≤ 2)
  simp at a
  omega

theorem dive (h : Enters S T) (l : Low d j T) : Low d j S :=
  ⟨fun e => l.1 (compose e h),fun a e => l.2 a (compose e h)⟩

theorem own (T : Mono) : Enters T (present (real T)) :=
  (NativeBranches.exact ..).mpr (RayShape.forth _)

theorem back (T : Mono) : Enters (present (real T)) T :=
  (NativeBranches.exact ..).mpr (RayShape.back _)

theorem lower {T : Tree 1} (hj : 2 ≤ j) (a : classAt d j T) (b : below d j T) :
    Low d (j-1) (present T) :=
  ⟨a.1.1, fun _ => by rw [Nat.sub_add_cancel (by omega)]; exact b⟩

theorem towerPays (big : 4096 ≤ h) :
    SortedSupply.E 12 h + 5 < CombReplay.tower (h/2+1) := by
  have index := TowerResidues.grow (h/16)
  have lin := CombBudget.linear h big
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show h/16 ≤ CombReplay.tower (h/16) by omega)
  have base : h ≤ CombReplay.tower (h/16+1) := by
    change _ ≤ 2^(CombReplay.tower (h/16))
    omega
  have grow := OuterReserveBudget.baseLE 12 h
  have a := OuterReserveBudget.expLinear (show 4096 ≤ SortedSupply.E 12 h by omega)
  apply Nat.lt_of_lt_of_le _ (CombBudget.mono (by omega : h/16+1+13 ≤ h/2+1))
  apply Nat.lt_of_lt_of_le _ (OuterReserveBudget.levels base 13)
  rw [show 13=12+1 by decide,SortedSupply.expStep 12 h]
  omega

#print axioms dMono
#print axioms price
#print axioms dSize
#print axioms dive
#print axioms own
#print axioms back
#print axioms lower
#print axioms towerPays
end TreeThree.FanCut
end
