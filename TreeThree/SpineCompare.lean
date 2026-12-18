import TreeThree.Surplus

/-!
Compare the diagonal weak-tree iteration with two earlier bounds.
Six applications of f starting at 8 pay for the iteration count in S.
The next diagonal step then covers S, leaving three more steps to pay
for the extra vertices and the final weak-tree history.
-/

namespace TreeThree.Spine
open GoucherRuns
open MarkerGrowth (iterate)

noncomputable def D : Nat → Nat → Nat
  | 0, x => weak x
  | d+1, x => iterate (D d) x x

private theorem advance {g : Nat → Nat} (h : ∀ x, x ≤ g x) (n x : Nat) :
    x ≤ iterate g n x := by
  induction n generalizing x with
  | zero => exact Nat.le_refl _
  | succ n ih => exact (h x).trans (ih (g x))

theorem grows (d x : Nat) : x ≤ D d x := by
  induction d generalizing x with
  | zero => exact (weakGrow x).le
  | succ d ih => exact advance ih x x

private theorem compareIter {g k : Nat → Nat} {m n x y t : Nat}
    (gain : ∀ x, x ≤ g x) (rise : ∀ x, x ≤ k x)
    (step : ∀ u v, t ≤ u → u ≤ v → g u ≤ k v)
    (start : t ≤ x) (le : x ≤ y) (count : m ≤ n) :
    iterate g m x ≤ iterate k n y := by
  induction m generalizing n x y with
  | zero => exact le.trans (advance rise n y)
  | succ m ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [iterate,iterate]
      exact ih (start.trans (gain x)) (step x y start le) (Nat.le_of_succ_le_succ count)

private theorem weakMono {x y : Nat} (h : x ≤ y) : weak x ≤ weak y :=
  FundingTail.peakMono (fun _ : TreeResearch.Tree 1 => True) (Nat.succ_le_succ h)

theorem mono (d : Nat) {x y : Nat} (h : x ≤ y) : D d x ≤ D d y := by
  induction d generalizing x y with
  | zero => exact weakMono h
  | succ d ih =>
    exact compareIter (grows d) (grows d) (fun _ _ _ le => ih le) (Nat.zero_le _) h h

theorem level {d e x : Nat} (h : d ≤ e) (hx : 1 ≤ x) : D d x ≤ D e x := by
  induction e with
  | zero => rw [Nat.eq_zero_of_le_zero h]
  | succ e ih =>
    rcases Nat.lt_or_eq_of_le h with lt|rfl
    · apply Nat.le_trans (ih (Nat.le_of_lt_succ lt))
      obtain ⟨n,rfl⟩ : ∃ n, x = n+1 := ⟨x-1, by omega⟩
      exact advance (grows e) n (D e (n+1))
    · exact Nat.le_refl _

private theorem twice {x : Nat} (hx : 1 ≤ x) : x+x ≤ D 2 x := by
  apply Nat.le_trans _ (level (show 1 ≤ 2 by decide) hx)
  exact iterGrow weak weakGrow x x

private theorem fiveIterations {d x : Nat} (hd : 3 ≤ d) (hx : 5 ≤ x) :
    D 2 (D 2 (D 2 (D 2 (D 2 x)))) ≤ D d x := by
  apply Nat.le_trans _ (level hd (by omega : 1 ≤ x))
  exact compareIter (m:=5) (grows 2) (grows 2) (fun _ _ _ le => mono 2 le)
    (Nat.zero_le x) (Nat.le_refl _) hx

private theorem fromSeven {m x : Nat} (start : 7 ≤ x) (count : m ≤ x) : f m ≤ D 1 x :=
  compareIter (g:=weak) (k:=weak) (fun z => (weakGrow z).le) (fun z => (weakGrow z).le)
    (fun _ _ _ le => weakMono le) (Nat.zero_le _) start count

private theorem compareF {m x : Nat} (start : 8 ≤ x) (count : m ≤ x) :
    iterate f m 8 ≤ D 2 x :=
  compareIter (fun z => (fGrow z).le) (grows 1)
    (fun _ _ hs le => fromSeven (hs.trans le) le) (by decide : 7 ≤ 8) start count

private theorem fMono {m n : Nat} (le : m ≤ n) : f m ≤ f n :=
  compareIter (g:=weak) (k:=weak) (fun z => (weakGrow z).le) (fun z => (weakGrow z).le)
    (fun _ _ _ h => weakMono h) (Nat.zero_le 7) (Nat.le_refl _) le

private theorem paid : Surplus.R + 3 ≤ iterate f 6 8 := by
  have gain (z : Nat) : 7+z ≤ f z := iterGrow weak weakGrow z 7
  have a : 9 ≤ f 8 := (by decide : 9 ≤ 7+8).trans (gain 8)
  have b := fMono a
  have c := gain (f (f 8))
  have d := gain (f (f (f 8)))
  have enough : f 9+10 ≤ f (f (f (f 8))) := by omega
  have e := fMono enough
  have last := gain (f (f (f (f (f 8)))))
  change f (f 9+10)+3 ≤ f (f (f (f (f (f 8)))))
  omega

private theorem reaches {x : Nat} (hx : 8 ≤ x) : Surplus.S ≤ D 2 (D 2 x) := by
  have n := paid.trans (compareF hx (by omega : 6 ≤ x))
  exact compareF (hx.trans (grows 2 x)) n

theorem surplus {d x : Nat} (hd : 3 ≤ d) (hx : weak 8 ≤ x) :
    Surplus.S + 20 + weak (Surplus.S + 20) < D d x := by
  have low := weakGrow 8
  have small : 8 ≤ x := by omega
  have u := twice (by omega : 1 ≤ x)
  have v := twice (by omega : 1 ≤ D 2 x)
  have first := reaches small
  have w := twice (by omega : 1 ≤ D 2 (D 2 x))
  have room : Surplus.S + 20 ≤ D 2 (D 2 (D 2 x)) := by omega
  have top := (weakMono room).trans (level (by decide : 0 ≤ 2) (by omega))
  have grow := weakGrow (Surplus.S + 20)
  have last := twice (by omega : 1 ≤ D 2 (D 2 (D 2 (D 2 x))))
  apply Nat.lt_of_lt_of_le _ (fiveIterations hd (by omega : 5 ≤ x))
  omega

theorem deedlit {d x : Nat} (hd : 3 ≤ d) (hx : weak 8 ≤ x) :
    D 2 (D 1 (weak 8)) < D d x := by
  have low := weakGrow 8
  have prior := (mono 1 hx).trans (level (by decide : 1 ≤ 2) (by omega))
  have first := mono 2 prior
  have u := grows 2 x
  have v := grows 2 (D 2 x)
  have next := twice (by omega : 1 ≤ D 2 (D 2 x))
  have tail := grows 2 (D 2 (D 2 (D 2 x)))
  have last := grows 2 (D 2 (D 2 (D 2 (D 2 x))))
  apply Nat.lt_of_lt_of_le _ (fiveIterations hd (by omega : 5 ≤ x))
  omega

#print axioms surplus
#print axioms deedlit
end TreeThree.Spine
