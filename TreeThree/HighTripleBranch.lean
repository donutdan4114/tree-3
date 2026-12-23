import TreeThree.HighInsertPatch

/-! A largest nontrivial child admits two different extensions costing
three vertices. The wider one cannot enter the narrower one. -/
namespace TreeThree.HighInsert
open NativeComb (Mono leaf compose)
open NativeBranches (Enters real graft constructorLaw forcedDive)
open CompilerMarkers (embSize)
open BinarySplit (high)
open MarkerRank (unary sizeGraft)
open ExtraCap.Gain

theorem tripleBranch {n} {a : Fin n → Mono} {i : Fin n}
    (big : high (real (graft 0 a))) (fit : 13 ≤ (graft 0 a).nodes.length)
    (maximal : ∀ j, (a j).nodes.length ≤ (a i).nodes.length)
    (large : 1 < (a i).nodes.length) :
    ∃ b d c, Patch a b 3 ∧ Patch a d 3 ∧ Patch a c 2 ∧
      ¬ Enters (graft 0 b) (graft 0 d) := by
  obtain ⟨m,d,f,g⟩ := unpack (real (a i))
  have af := (NativeBranches.exact ..).mpr f
  have sz : (graft 0 d).nodes.length = (a i).nodes.length :=
    Nat.le_antisymm (embSize ((NativeBranches.exact ..).mpr g)) (embSize af)
  have pos : 1 ≤ m := by
    by_contra bad
    have : m = 0 := by omega
    subst m
    rw [sizeGraft] at sz
    simp at sz
    omega
  have below (j) : (d j).nodes.length < (a i).nodes.length := (smaller d j).trans_eq sz
  let d₂ := put (put d leaf) leaf
  let d₃ := put d₂ leaf
  have small₂ : ∀ j, (d₂ j).nodes.length < (a i).nodes.length :=
    addLeaf large (addLeaf large below)
  have small₃ : ∀ j, (d₃ j).nodes.length < (a i).nodes.length := addLeaf large small₂
  have k₂ : Enters (a i) (graft 0 d₂) := compose af (keepDouble d)
  have k₃ : Enters (a i) (graft 0 d₃) := compose k₂ (keeps d₂ leaf)
  have s₂ : (graft 0 d₂).nodes.length = (a i).nodes.length + 2 := (doubleSize d).trans (by rw [sz])
  have s₃ : (graft 0 d₃).nodes.length = (a i).nodes.length + 3 := (size d₂ leaf).trans (by rw [s₂]; rfl)
  let mid := put (put d leaf) (unary leaf)
  have two : (unary leaf).nodes.length = 2 := (MarkerRank.stemSize 1 _).trans rfl
  have km : Enters (a i) (graft 0 mid) :=
    compose af (compose (keeps d leaf) (keeps (put d leaf) (unary leaf)))
  have sm : (graft 0 mid).nodes.length = (a i).nodes.length + 3 := by
    change (extra (put d leaf) (unary leaf)).nodes.length = _
    rw [size,two]
    change (extra d leaf).nodes.length + 2 = _
    rw [size,sz]
    rfl
  have block : ¬ Enters (graft 0 a) (graft 0 mid) := by
    by_cases width : 2 < (a i).nodes.length
    · apply childBarrier i
      intro j
      cases j using Fin.cases with
      | zero => exact two.trans_lt width
      | succ k => exact addLeaf large below k
    intro e
    have := embSize e
    omega
  have left := onePatch big k₃ s₃ (branching (by omega) _) (childBarrier i small₃)
    (fun j => by have := maximal j; omega)
  have right := onePatch big km sm (branching (by omega) _) block
    (fun j => by have := maximal j; omega)
  refine ⟨_,_,_,left,right,onePatch big k₂ s₂ (branching (by omega) _)
    (childBarrier i small₂) (fun j => by have := maximal j; omega),?_⟩
  intro e
  rcases (constructorLaw ..).mp e with ⟨_,f,_,sub⟩|⟨j,dive⟩
  · have cmp := sub i
    rw [plug,if_pos rfl,plug] at cmp
    split at cmp
    · obtain ⟨j,dive⟩ := forcedDive _ _ _ _ (show m+2 < m+3 by omega) cmp
      have h := smaller mid j
      have := embSize dive
      omega
    have h := maximal (f i)
    have := embSize cmp
    omega
  exact right.avoid j (compose left.keep dive)

#print axioms tripleBranch
end TreeThree.HighInsert
