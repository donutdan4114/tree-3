import TreeThree.BandShape

/-! Count occurrences of the largest permitted number of long arms.
At a fixed count, starting with one such occurrence gives a new class
that excludes any additional band. -/
namespace TreeThree.Band
open NativeBranches FundingShapes

def Good (A : Bi → Prop) :=
  (∀ {S}, A S → Line S) ∧
  (∀ {S T} (a m : Nat), A S → A T → ¬ Enters (band a m S) T)

inductive Stack (A : Bi → Prop) (d : Nat) : Nat → Bi → Prop where
  | base {S : Bi} (h : A S) : Stack A d 0 S
  | step {S : Bi} {r : Nat} (a m : Nat) (le : a ≤ d) (h : Stack A d r S) :
      Stack A d (if a=d then r+1 else r) (band a m S)

def Top (A : Bi → Prop) (d : Nat) : Nat → Bi → Prop
  | 0 => A
  | r+1 => fun T => ∃ m S, Stack A d r S ∧ T = band d m S

variable {A : Bi → Prop} {d r s k m n : Nat} {S T : Bi}

theorem Stack.line (ok : Good A) (h : Stack A d r S) : Line S := by
  induction h with
  | base h => exact ok.1 h
  | step a m _ _ ih => exact .step a m ih

theorem includeTop (hs : Top A d r S) : Stack A d r S := by
  cases r with
  | zero => exact .base hs
  | succ r =>
    obtain ⟨m,X,h,rfl⟩ := hs
    simpa using Stack.step d m (Nat.le_refl d) h

theorem expand (hs : Stack (Top A (d+1) r) d k S) : Stack A (d+1) r S := by
  induction hs with
  | base h => exact includeTop h
  | step a m le _ ih =>
    have ne : a ≠ d+1 := by omega
    simpa [ne] using Stack.step a m (Nat.le.step le) ih


private theorem atBase {a : Nat} (ok : Good A) (hs : Stack A d r S) (ht : A T)
    (cmp : Enters (band a m S) T) : False := by
  induction hs generalizing a m with
  | base h => exact ok.2 a m h ht cmp
  | step _ _ _ _ ih => exact ih (drop cmp)

theorem order (ok : Good A) (hs : Stack A d r S) (ht : Stack A d s T)
    (cmp : Enters S T) : r ≤ s := by
  induction ht generalizing r S with
  | base h =>
    cases hs with
    | base => exact Nat.zero_le _
    | step _ _ _ tail => exact (atBase ok tail h cmp).elim
  | step b n le _ ih =>
    cases hs with
    | base => exact Nat.zero_le _
    | step a m ha tail =>
      rcases casesBand (Stack.line ok tail) cmp with ⟨ab,_,hit⟩|dive
      · have := ih tail hit
        split <;> split <;> omega
      · have := ih (Stack.step a m ha tail) dive
        exact Nat.le_trans this (by split <;> omega)

theorem topGood (ok : Good A) (d r : Nat) : Good (Top A d r) := by
  cases r with
  | zero => exact ok
  | succ r =>
    refine ⟨fun h => Stack.line ok (includeTop h),?_⟩
    intro S T a m hs ht cmp
    obtain ⟨n,Y,hy,rfl⟩ := ht
    have above := includeTop hs
    have hit : Enters S Y := by
      rcases casesBand (Stack.line ok above) cmp with ⟨_,_,h⟩|h
      · exact h
      · exact drop h
    exact (Nat.not_succ_le_self _) (order ok above hy hit)

theorem reflect (ok : Good A) (hs : Stack A d r S) (ht : Stack A d r T)
    (cmp : Enters (band d m S) (band d n T)) : m ≤ n ∧ Enters S T := by
  rcases casesBand (Stack.line ok hs) cmp with ⟨_,le,sub⟩|dive
  · exact ⟨by omega,sub⟩
  · have above : Stack A d (r+1) (band d m S) :=
      includeTop (show Top A d (r+1) (band d m S) from ⟨m,S,hs,rfl⟩)
    exact ((Nat.not_succ_le_self _) (order ok above ht dive)).elim

#print axioms order
#print axioms topGood
#print axioms reflect
end TreeThree.Band
