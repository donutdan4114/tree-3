import TreeThree.EJPreludeMarker

/-! Opening the D residual at turn five. The main terms have a green
root, a single 0111 arm, and shorter side arms. Any comparison of
two such terms consumes the 0111 position first. -/
namespace TreeThree.DPrelude
open NativeBranches FundingShapes EJPrelude
open OpeningAD (first second)
open Small (hit)
open Opening (after)
open OpeningHC (D)

def Raw (T : Bi) :=
  after hit D (real T) ∧ ¬ Enters blocker T ∧ Enters (M 2) T

def green (k : Nat) := stem C k (leaf C)

inductive Tiny : Bi → Prop where
  | blue : Tiny (leaf B)
  | stem (k : Nat) (low : k ≤ 2) : Tiny (green k)
  | marked : Tiny (M 0)

variable {S T : Bi} {n m : Nat} {xs : Fin n → Bi} {ys : Fin m → Bi}

theorem Tiny.size (h : Tiny T) : T.nodes.length ≤ 3 := by
  cases h with
  | blue => exact (by decide : 1 ≤ 3)
  | stem k low => rw [green,EChain.stemSize]; omega
  | marked => rw [markerSize]; omega

private theorem Tiny.safe (h : Tiny T) :
    ¬Enters first T ∧ ¬Enters second T ∧ ¬Enters blocker T := by
  cases h with
  | blue =>
    refine ⟨?_,?_,?_⟩ <;> intro e <;>
      obtain ⟨j,_⟩ := forcedDive _ _ _ _ (by decide) e <;> exact j.elim0
  | stem k =>
    exact ⟨EChain.blue_not_stem _ k,EChain.blue_not_stem _ k,EChain.blue_not_stem _ k⟩
  | marked => exact ⟨((after_iff _).mp (markerAfter 0)).2.1,
      ((after_iff _).mp (markerAfter 0)).2.2,noBlocker 0⟩

def arms (xs : Fin n → Bi) : Fin (n+1) → Bi := Fin.cases (M 2) xs

def frame (xs : Fin n → Bi) := graft C (arms xs)

@[simp] theorem main (xs : Fin n → Bi) : arms xs 0 = M 2 := rfl
@[simp] theorem slot (xs : Fin n → Bi) (i : Fin n) : arms xs i.succ = xs i := rfl

theorem frameSize (xs : Fin n → Bi) :
    (frame xs).nodes.length = 5 + ((List.finRange n).map fun i => (xs i).nodes.length).sum := by
  rw [frame,GoucherSize.sizeGraft]
  simp [List.finRange,List.ofFn_succ,markerSize,Function.comp_def]
  omega

private theorem small (ok : ∀ i, Tiny (xs i)) (i : Fin (n+1)) :
    (arms xs i).nodes.length ≤ 4 := by
  cases i using Fin.cases with
  | zero => rw [main,markerSize]
  | succ j => exact Nat.le.step (ok j).size

private theorem above {c : Fin 2} {f : Fin m → Bi} (ok : ∀ i, Tiny (xs i))
    (ne : c ≠ C) (large : 4 < (graft c f).nodes.length) :
    ¬Enters (graft c f) (frame xs) := by
  intro cmp
  rcases (constructorLaw ..).mp cmp with ⟨eq,_⟩|⟨i,dive⟩
  · exact ne eq
  exact (Nat.not_le_of_lt large) ((EChain.mono dive).trans (small ok i))

theorem noExtra (ok : ∀ i, Tiny (xs i)) : ¬Enters (M 3) (frame xs) :=
  above ok (by decide) (by exact Nat.lt_succ_self 4)

def high := unary C (unary C (M 2))

theorem noHigh (ok : ∀ i, Tiny (xs i)) : ¬Enters high (frame xs) := by
  intro cmp
  rcases (constructorLaw ..).mp cmp with ⟨_,f,_,sub⟩|⟨i,dive⟩
  · exact (by decide : ¬5≤4) ((EChain.mono (sub 0)).trans (small ok (f 0)))
  exact (by decide : ¬6≤4) ((EChain.mono dive).trans (small ok i))

private theorem ban {f : Fin m → Bi}
    (a : ¬Enters (graft B f) (M 2)) (b : ∀ i, ¬Enters (graft B f) (xs i)) :
    ¬Enters (graft B f) (frame xs) := by
  intro cmp
  rcases (constructorLaw ..).mp cmp with ⟨eq,_⟩|⟨i,dive⟩
  · contradiction
  cases i using Fin.cases with
  | zero => exact a dive
  | succ j => exact b j dive

theorem frameRaw (ok : ∀ i, Tiny (xs i)) : Raw (frame xs) := by
  obtain ⟨mark,a,b⟩ := (after_iff _).mp (markerAfter 2)
  refine ⟨(after_iff _).mpr ⟨GoucherSize.viaChild C (arms xs) 0 mark,
    ban a (fun i => (ok i).safe.1), ban b (fun i => (ok i).safe.2.1)⟩,
    ban (noBlocker 2) (fun i => (ok i).safe.2.2),?_⟩
  exact (constructorLaw ..).mpr (.inr ⟨0,EChain.self _⟩)

theorem frameMatch (ok : ∀ i, Tiny (ys i)) (cmp : Enters (frame xs) (frame ys)) :
    ∃ f : Fin n → Fin m, (∀ i j, f i=f j → i=j) ∧ ∀ i, Enters (xs i) (ys (f i)) := by
  rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,sub⟩|⟨i,dive⟩
  · have fixed : f 0 = 0 := by
      have e := sub 0
      cases h : f 0 using Fin.cases with
      | zero => rfl
      | succ j =>
        rw [h,main,slot] at e
        have le := (EChain.mono e).trans (ok j).size
        rw [markerSize] at le
        omega
    have into (i : Fin n) : ∃ j : Fin m, f i.succ = j.succ := by
      cases h : f i.succ using Fin.cases with
      | zero => exact (i.succ_ne_zero (inj _ _ (h.trans fixed.symm))).elim
      | succ j => exact ⟨j,rfl⟩
    let g (i : Fin n) := (into i).choose
    refine ⟨g,?_,?_⟩
    · intro i j e
      exact Fin.succ_inj.mp (inj _ _ ((into i).choose_spec.trans
        ((congrArg Fin.succ e).trans (into j).choose_spec.symm)))
    intro i
    have t := sub i.succ
    rw [slot,(into i).choose_spec,slot] at t
    exact t
  · have le := (EChain.mono dive).trans (small ok i)
    change (frame xs).nodes.length ≤ 4 at le
    rw [frameSize] at le
    omega

#print axioms frameRaw
#print axioms frameMatch
end TreeThree.DPrelude
