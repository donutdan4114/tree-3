import TreeThree.TwinCodeDefs

/-! Marked comparisons cancel the raised marker, and low comparisons
cancel the unraised marker. A comparison from low to marked sends the
data arm to a retained original arm. -/
namespace TreeThree.Twin
open TreeResearch NativeBranches FundingShapes EJ
open T5 (arms pair)
open Shift (Payload Clean)
open MixedOrder (main frameEnter Fits)

variable {w P A X Y : Bi} {n m : Nat} {xs : Fin n → Bi} {ys : Fin m → Bi}

open T5 (frame)
open EightFour (pairSize)

theorem tagBlue (b : Has P) : Has (tag P) :=
  into b (into (SevenArms.up _) (SevenArms.up _))

theorem tagClean (c : Clean P) : Clean (tag P) :=
  ShiftGood.unitClean (ShiftGood.unitClean c)

theorem blue (b : Has P) (_c : Clean P) (i : Form w P) : Has i.out := by
  cases i with
  | low => exact into b (main _)
  | root => exact tagBlue b
  | frame => exact into (tagBlue b) (main _)

theorem clean (_b : Has P) (c : Clean P) (i : Form w P) : Clean i.out := by
  cases i with
  | low _ _ d _ => exact Nine.cleanPair c d
  | root => exact tagClean c
  | frame xs ok _ =>
    have all (j) : Clean (arms (tag P) xs j) := by
      cases j using Fin.cases with
      | zero => exact tagClean c
      | succ k => exact ok k
    exact ⟨T5.Good.node (fun j => (all j).1),T5.Good.node (fun j => (all j).2)⟩

private theorem frameSize (X : Bi) (xs : Fin n → Bi) :
    (frame X xs).nodes.length =
      1 + (X.nodes.length + ((List.finRange n).map (fun i => (xs i).nodes.length)).sum) := by
  rw [frame,GoucherSize.sizeGraft]
  simp only [List.finRange,List.map_ofFn]
  simp only [List.ofFn_succ,T5.main,T5.slot,Function.comp_def,List.sum_cons]

theorem fee (i : Form w P) : i.out.nodes.length ≤ i.old.nodes.length + (P.nodes.length+1) := by
  have pos := List.length_pos_of_mem (unary B w).root
  cases i with
  | low => rw [Form.out,Form.old,pairSize]; omega
  | root => rw [Form.out,Form.old,tag,T5.unarySize,T5.unarySize]; omega
  | frame => rw [Form.out,Form.old,frameSize,frameSize,tag,T5.unarySize,T5.unarySize]; omega

theorem contains (P : Bi) : Enters P (tag P) := into (SevenArms.up _) (SevenArms.up _)

theorem below (e : Enters (unary C A) (graft C xs)) : ∃ i, Enters A (xs i) := by
  rcases (constructorLaw ..).mp e with ⟨_,f,_,sub⟩|⟨j,d⟩
  · exact ⟨f 0,sub 0⟩
  exact ⟨j,into (SevenArms.up _) d⟩

theorem larger (X : Bi) (xs : Fin n → Bi) : ¬ Enters (frame X xs) X := by
  intro e
  have bound := EChain.mono e
  rw [frameSize] at bound
  omega

theorem noPairTag (P A : Bi) : ¬ Enters (pair P A) (tag P) := by
  intro e
  obtain ⟨_,f⟩ := forcedDive _ _ _ _ (by decide : 1 < 2) e
  obtain ⟨_,g⟩ := forcedDive _ _ _ _ (by decide : 1 < 2) f
  exact larger P (fun _ : Fin 1 => A) g

private theorem noTagPair (clear : ¬ Enters P Y) : ¬ Enters (tag P) (pair P Y) := by
  intro e
  obtain ⟨i,d⟩ := below e
  rcases EJPrelude.twoCases i with rfl|rfl
  · have bound : (unary C P).nodes.length ≤ P.nodes.length := EChain.mono d
    rw [T5.unarySize] at bound
    omega
  exact clear (into (SevenArms.up _) d)

private theorem sameMarker (hit : Enters P X) (free : ∀ j, ¬ Enters P (ys j))
    (e : Enters (frame X xs) (frame X ys)) : Fits xs ys := by
  rcases (constructorLaw ..).mp e with ⟨_,f,inj,sub⟩|⟨i,d⟩
  · exact MixedOrder.cancel (z:=X) ⟨f,fun {_ _} => inj _ _,sub⟩
  cases i using Fin.cases with
  | zero => exact (larger X xs d).elim
  | succ j => exact (free j (into hit (into (main _) d))).elim

private theorem lowOrder (no : ¬ Enters P Y) (e : Enters (pair P X) (pair P Y)) :
    Enters X Y := by
  obtain ⟨_,_,sub⟩ := sameMarker (EChain.self P)
    (xs:=fun _ : Fin 1 => X) (ys:=fun _ : Fin 1 => Y) (fun _ => no) e
  exact sub 0

private theorem cross (free : ∀ j, ¬ Enters P (ys j))
    (e : Enters (pair P A) (frame (tag P) ys)) (z : Bi) : Enters A (frame z ys) := by
  rcases (constructorLaw ..).mp e with ⟨_,f,inj,sub⟩|⟨i,d⟩
  · have fixed : f 0 = 0 := by
      have h := sub 0
      cases eq : f 0 using Fin.cases with
      | zero => rfl
      | succ j => rw [eq] at h; exact (free j h).elim
    have h := sub 1
    cases eq : f 1 using Fin.cases with
    | zero => exact absurd (inj _ _ (eq.trans fixed.symm)) (by decide)
    | succ j =>
      rw [eq] at h
      exact into h (rootChild (a:=arms z ys) j.succ)
  cases i using Fin.cases with
  | zero => exact (noPairTag P A d).elim
  | succ j => exact (free j (into (main _) d)).elim

theorem reflect (_s : Payload w) (_b : Has P) (_c : Clean P) {i j : Form w P}
    (e : Enters i.out j.out) : Enters i.old j.old := by
  cases i with
  | low A _ _ _ =>
    cases j with
    | low _ _ _ no => exact lowOrder no e
    | root => exact (noPairTag _ _ e).elim
    | frame _ _ no => exact cross no e _
  | root =>
    cases j with
    | low _ _ _ no => exact (noTagPair no e).elim
    | root => exact EChain.self _
    | frame => exact main _
  | frame xs _ _ =>
    cases j with
    | low _ _ _ no => exact (noTagPair no (into (main _) e)).elim
    | root => exact (larger _ _ e).elim
    | frame _ _ no => exact frameEnter (sameMarker (contains P) no e) _

#print axioms blue
#print axioms clean
#print axioms fee
#print axioms reflect
end TreeThree.Twin
