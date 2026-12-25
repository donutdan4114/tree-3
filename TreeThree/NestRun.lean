import TreeThree.NestFill
import TreeThree.NestCost

/-! For each outer level the current input sets a fresh dimension. Each coordinate runs the entire lower construction. -/
noncomputable section
namespace TreeThree.NestRun
open TreeResearch
open ProfileTrees (E)
open GuardTriple (gain)
open GoucherRuns (weak weakGrow)
open VectorTag (mass hits)
open VectorRun (Allowed Run countdown)
open RayShape (node tip)
open MarkerGrowth (iterate)
open NestGrowth (vec H phi grow rise)
variable {A Q V : Tree 1} {m k i d t z : Nat} {f : Fin m → Tree 1}
  {xs ws : List (Tree 1)} {R : Nat → Tree 1} {C : Nat → Nat → Tree 1}

open NestCost (space room)
def Stage (A : Tree 1) (f : Fin m → Tree 1) (C : Nat → Nat → Tree 1)
    (k i : Nat) :=
  ∀ {t z : Nat} {xs : List (Tree 1)}, 32 ≤ z → i ≤ z → Allowed A xs →
    mass xs ≤ room k z i → 3*A.n+6*k+11+weak z ≤ t →
    Run A f t (H i z) (Fill C xs i 0)

theorem digits (a : E A (node f)) (eq : A.n = (node f).n)
    (ok : Valid A Q R C) (stage : Stage A f C k i)
    (hz : 32 ≤ z) (lt : i < z) (hd : d ≤ z) (good : Allowed A xs)
    (budget : mass xs ≤ space k z i d) (fit : 3*A.n+6*k+11+weak z ≤ t) :
    Run A f t (vec (H i) d z) (Fill C xs i d) := by
  induction d generalizing z t xs with
  | zero =>
    rw [vec]
    exact stage hz lt.le good (budget.trans (NestCost.closeSpace _ lt)) fit
  | succ d ih =>
    rw [vec]
    have step (r) (hr : r < z) (u) (hu : z ≤ u) (v) (hv : 3*A.n+6*k+11+weak u ≤ v) :
        Run A f v (vec (H i) d u)
          (fun ys => Fill C xs i (d+1) ys ∧ hits (C i d) ys = hits (C i d) xs + r) := by
      have allowed : Allowed A (xs ++ List.replicate r (C i d)) := by
        refine ⟨List.append_ne_nil_of_left_ne_nil good.1 _,?_⟩
        intro W mem
        rcases List.mem_append.mp mem with m|m
        · exact good.2 W m
        rw [(List.mem_replicate.mp m).2]
        exact (ok i d).2.1
      have paid := NestCost.update hz lt hd (ok i d).1 budget hr hu
      exact (ih (hz.trans hu) (lt.trans_le hu) (by omega) allowed paid hv).imp
        (fun _ e => e.record ok)
    exact (countdown a eq (NestGrowth.vecGrow (grow i) d) (by omega : 1 ≤ z) fit step).imp
      (fun _ h => h.1)

theorem stages (a : E A (node f)) (eq : A.n = (node f).n)
    (ok : Valid A Q R C) (k i : Nat) : Stage A f C k i := by
  induction i with
  | zero =>
    intro t z xs hz _ good budget fit
    rw [H]
    exact VectorRun.row eq good ⟨[],by simp,by simp⟩ (by omega) (NestCost.charge hz budget fit)
  | succ i ih =>
    intro t z xs hz hi good budget fit
    rw [H]
    exact (digits a eq ok ih hz hi le_rfl good
      (budget.trans (NestCost.openSpace _ _ _)) fit).imp (fun _ h => h.restrict)

#print axioms digits
#print axioms stages
end TreeThree.NestRun
end
