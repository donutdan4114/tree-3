import TreeThree.SafeLow
import TreeThree.SafeGrowth

/-! Use arbitrarily many replays without introducing the tag 011. -/
namespace TreeThree.SafeGrowth
open TreeResearch GlobalExchange Small GoucherRuns SafePair
open MarkerGrowth (iterate)
open NativeBranches (real Enters)
open NativeAddresses (present)

theorem lowWrap {T : Bi} (a : Low T) (U : Tree 1) : Low (wrap T U) := by
  refine ⟨good (represent a.1) _,?_⟩
  intro e
  have cmp : Enters (EChain.tag 2) (pair (data T) (present U)) :=
    (NativeBranches.exact ..).mpr e
  rcases (NativeBranches.constructorLaw ..).mp cmp with ⟨bad,_⟩|⟨i,k⟩
  · contradiction
  rcases EJPrelude.twoCases i with rfl|rfl
  · change Enters (EChain.tag 2) (data T) at k
    obtain ⟨f⟩ := (NativeBranches.exact ..).mp k
    obtain ⟨g⟩ := (DModel.original a.1.1.1).2
    exact a.2 ⟨g.comp f⟩
  change Enters (EChain.tag 2) (FundingShapes.pureC (present U)) at k
  obtain ⟨f⟩ := (NativeBranches.exact ..).mp k
  have bad : FundingShapes.C = FundingShapes.B := f.label (0 : Fin 3)
  contradiction

theorem liftLow {n t : Nat} (pos : 0 < n) (h : n ≤ peak t Low) :
    gain n ≤ peak (t+3) Low := by
  obtain ⟨xs,ok,all,len⟩ := (peakSpec t Low).1
  obtain ⟨ys,play,more,tr⟩ := replay (k:=t+3) (x:=1) ok
    (fun T m => (all T m).1) (by decide) (by omega)
  have hi := (peakSpec (t+3) Low).2 ys play (by
    intro Y m
    obtain ⟨T,v,U,rfl⟩ := tr Y m
    exact lowWrap (all T v) U)
  have enough : gain xs.length ≤ ys.length := more (by intro e; rw [e] at len; simp at len; omega)
  rcases Nat.eq_or_lt_of_le (show n ≤ xs.length by omega) with e|lt
  · rw [e]; exact enough.trans hi
  exact (strict lt).le.trans (enough.trans hi)

theorem ramp {n t : Nat} (pos : 0 < n) (h : n ≤ peak t Low) (d : Nat) :
    iterate gain d n ≤ peak (t+3*d) Low := by
  induction d generalizing n t with
  | zero => exact h
  | succ d ih =>
    rw [iterate,show t+3*(d+1) = t+3+3*d by omega]
    exact ih (pos.trans (rise n)) (liftLow pos h)

theorem last (f : Nat → Nat) (n x : Nat) :
    iterate f (n+1) x = f (iterate f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [iterate,ih]; rfl

theorem funds {n : Nat} (lo : 20 ≤ n) : 3*n+1 ≤ gain n := by
  have a := iterGrow weak weakGrow (n-1) 1
  have m : weak n ≤ weak (iterate weak (n-1) 1) :=
    FundingTail.peakMono _ (by omega)
  have q := FanGuard.quartic lo
  have b := Nat.mul_le_mul_right n (by omega : 4 ≤ n)
  have c := Nat.mul_le_mul_left n (show 1 ≤ n*n by omega)
  have d := Nat.mul_le_mul_left n c
  rw [Nat.mul_one] at d
  unfold gain
  conv => rhs; rw [show n=n-1+1 by omega,last]
  omega

theorem iterSteps {g : Nat → Nat} (up : ∀ x, x < g x) {a b x : Nat} (ab : a ≤ b) :
    iterate g a x ≤ iterate g b x := by
  induction b,ab using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ b _ ih => rw [last]; exact ih.trans (up _).le

noncomputable def pay (n x : Nat) := iterate gain x n
noncomputable def jump (n m : Nat) := iterate (pay n) m 0

theorem pays {n : Nat} (lo : 20 ≤ n) (x : Nat) : x + 20 ≤ pay n x := by
  have := iterGrow gain rise x n
  unfold pay
  omega

theorem paid {n : Nat} (lo : 20 ≤ n) (h : n ≤ peak 8 Low) (x : Nat) :
    3*pay n x + 1 ≤ peak (8+3*(x+1)) Low := by
  have available := ramp (by omega) h (x+1)
  rw [last] at available
  have := pays lo x
  exact (funds (show 20 ≤ pay n x by omega)).trans available

#print axioms lowWrap
#print axioms ramp
#print axioms funds
#print axioms paid
end TreeThree.SafeGrowth
