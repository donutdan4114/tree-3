import TreeThree.EJPreludeDefs
import TreeThree.EChainCore

/-! The unary markers and binary lists used for the J cases.
All size parameters k count the leaves of a zero star. -/
namespace TreeThree.EJPrelude
open NativeBranches FundingShapes
open Opening (after)
open OpeningHC (D)
open Small (hit)
open OpeningAD (first second)

def M (k : Nat) := EChain.tag (k+1)

def pack : List Nat → Bi
  | [] => leaf C
  | k::ks => fork C (M k) (pack ks)

theorem markerSize (k : Nat) : (M k).nodes.length = k+2 := EChain.tagSize _

theorem packSize (xs : List Nat) : (pack xs).nodes.length = 1 + (xs.map (· + 3)).sum := by
  induction xs with
  | nil => rfl
  | cons k ks ih =>
    rw [pack,fork,GoucherSize.sizeGraft]
    simp [List.finRange,List.ofFn_succ,markerSize,ih]
    omega

theorem markerOrder {k l : Nat} (cmp : Enters (M k) (M l)) : k ≤ l := by
  have bound := EChain.mono cmp
  rw [markerSize,markerSize] at bound
  omega

theorem noStem {k : Nat} {xs : Fin k → Bi} {c : Fin 2} (low : 1 < k) (l : Nat) :
    ¬ Enters (graft c xs) (stem C l (leaf C)) := by
  induction l with
  | zero =>
    intro cmp
    obtain ⟨i,_⟩ := forcedDive _ _ _ _ (by omega : 0 < k) cmp
    exact i.elim0
  | succ l ih =>
    intro cmp
    rw [FundingShapes.stem] at cmp
    obtain ⟨_,dive⟩ := forcedDive _ _ _ _ low cmp
    exact ih dive

theorem noMarker {k : Nat} {xs : Fin k → Bi} {c : Fin 2} (low : 1 < k) (l : Nat) :
    ¬ Enters (graft c xs) (M l) := by
  intro cmp
  rw [M,EChain.tag] at cmp
  obtain ⟨_,dive⟩ := forcedDive _ _ _ _ low cmp
  exact noStem low l dive

theorem notMarker {k : Nat} {xs : Fin k → Bi} (low : 2 < k) (l : Nat) :
    ¬ Enters (graft C xs) (M l) := noMarker (by omega) _

theorem twoCases (i : Fin 2) : i=0 ∨ i=1 :=
  (by decide : ∀ i : Fin 2, i=0 ∨ i=1) i

theorem notPack {k : Nat} {xs : Fin k → Bi} (low : 2 < k) (ys : List Nat) :
    ¬ Enters (graft C xs) (pack ys) := by
  induction ys with
  | nil =>
    intro cmp
    obtain ⟨i,_⟩ := forcedDive _ _ _ _ (by omega : 0 < k) cmp
    exact i.elim0
  | cons y ys ih =>
    intro cmp
    obtain ⟨i,dive⟩ := forcedDive _ _ _ _ low cmp
    rcases twoCases i with rfl|rfl
    · exact notMarker low y dive
    exact ih dive

theorem noBlocker (k : Nat) : ¬ Enters blocker (M k) := by
  intro cmp
  rcases (constructorLaw ..).mp cmp with ⟨_,_,_,into⟩|⟨_,dive⟩
  · exact noStem (by decide : 1 < 2) k (into 0)
  exact EChain.blue_not_stem _ k dive

theorem markerSafe (k : Nat) : Safe (M k) :=
  ⟨noBlocker _,notMarker (by decide) _,notMarker (by decide) _,notMarker (by decide) _⟩

theorem markerAfter (k : Nat) : after hit D (real (M k)) := by
  apply (after_iff _).mpr
  refine ⟨⟨number _ [] (M k).root,?_⟩,?_,noMarker (by decide) _⟩
  · change (M k).colour (address _ (number _ _ _)) = B
    rw [numberSpec]
    rfl
  intro cmp
  rcases (constructorLaw ..).mp cmp with ⟨_,_,_,into⟩|⟨_,dive⟩
  · exact EChain.blue_not_stem _ k (into 0)
  exact EChain.blue_not_stem _ k dive

private theorem inherited {n : Nat} {xs : Fin n → Bi}
    (h : ∀ k, ¬ Enters (graft B xs) (M k)) (ys : List Nat) :
    ¬ Enters (graft B xs) (pack ys) := by
  induction ys with
  | nil => exact EChain.blue_not_stem _ 0
  | cons y ys ih =>
    intro e
    rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨i,dive⟩
    · contradiction
    rcases twoCases i with rfl|rfl
    · exact h y dive
    exact ih dive

theorem packSafe (xs : List Nat) : Safe (pack xs) :=
  ⟨inherited noBlocker xs,notPack (by decide) xs,
    notPack (by decide) xs,notPack (by decide) xs⟩

theorem packAfter {xs : List Nat} (h : 0 < xs.length) : after hit D (real (pack xs)) := by
  apply (after_iff _).mpr
  refine ⟨?_,inherited (fun k => ((after_iff _).mp (markerAfter k)).2.1) xs,
    inherited (fun k => ((after_iff _).mp (markerAfter k)).2.2) xs⟩
  cases xs with
  | nil => contradiction
  | cons k ks =>
    exact GoucherSize.viaChild C (fun i : Fin 2 => if i.val=0 then M k else pack ks)
      0 (((after_iff _).mp (markerAfter k)).1)

theorem markerMin (k : Nat) : Enters (M 0) (M k) := by
  have green (l : Nat) : Enters (leaf C) (stem C l (leaf C)) := by
    cases l with
    | zero => exact EChain.self _
    | succ n =>
      exact (constructorLaw ..).mpr
        (.inl ⟨rfl,Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩)
  exact (constructorLaw ..).mpr (.inl ⟨rfl,id,fun _ _ h => h,fun _ => green k⟩)

theorem tagged {xs : List Nat} (h : 0 < xs.length) : Enters (M 0) (pack xs) := by
  cases xs with
  | nil => contradiction
  | cons k ks => exact (constructorLaw ..).mpr (.inr ⟨0,markerMin k⟩)

end TreeThree.EJPrelude
