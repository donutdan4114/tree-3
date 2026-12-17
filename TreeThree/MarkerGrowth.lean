import TreeThree.Cascade

/-!
Lengths of nested marker blocks. The argument n is the initial budget
of the history supplying the markers. The argument t is the current
budget of the new play. A one-item block provides a large fallback
whenever two independent recursive payloads would be too costly.
-/
namespace TreeThree.MarkerGrowth
open Layers Bound

def L : Nat → Nat → Nat → Nat
  | 0, _, t => Cascade.close t - t
  | d+1, n, t =>
    if t < 6*(n+6) then Cascade.close (t-n-5) - (t-n-5)
    else Amplify.series (L d (n+1)) ((L d (n+1)) ((t-n-6)/2)) (t-n-6-(t-n-6)/2)

theorem stepZero (t : Nat) : step 0 t = 2*t := by
  unfold step
  split
  · omega
  split
  · omega
  · rw [ack_two]; omega

theorem closeDouble (t : Nat) : Cascade.close t = 2*run 1 (top t) t := by
  rw [Cascade.close,run,stepZero]

private theorem atLeastTwice (t : Nat) : 2*t ≤ Cascade.close t := by
  rw [closeDouble]
  have h : t ≤ run 1 (top t) t := run_more 1 t (Nat.zero_le _)
  omega

private theorem closePow {t : Nat} (ht : 4 ≤ t) : 2^t ≤ Cascade.close t := by
  have enough : 1 ≤ top t := by unfold top; omega
  have lev : step 1 t ≤ run 1 (top t) t := run_more 1 t enough
  have clock : step 1 t = 2^(t-1) := by
    rw [step, if_neg (by omega), if_neg (by omega)]
    change ack 3 (t-4)+3 = _
    rw [ack_three,show t-4+3=t-1 by omega]
  have twice : 2^t = 2^(t-1)*2 := by rw [←Nat.pow_succ, show (t-1).succ=t by omega]
  rw [closeDouble,twice]
  omega

private theorem linear (t : Nat) (large : 6 ≤ t) : 9*t+2 ≤ 2^t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le large
  clear large
  induction k with
  | zero => decide
  | succ k ih => rw [←Nat.add_assoc,Nat.pow_succ]; omega

private theorem firstTwo {g : Nat → Nat} {c : Nat} (hc : 2 ≤ c) (l : Nat) :
    g l + g (l+g l-1) ≤ Amplify.series g c l := by
  obtain ⟨k,rfl⟩ : ∃ k, c=k+1+1 := ⟨c-2,by omega⟩
  rw [Amplify.series,Amplify.series]
  omega

/-- The first two tail blocks alone suffice for a linear lower bound. -/
theorem big (d n t : Nat) (h : 2*(n+6) ≤ t) : 4*t+2 ≤ L d n t := by
  induction d generalizing n t with
  | zero =>
    rw [L]
    have := closePow (by omega : 4 ≤ t)
    have := linear t (by omega)
    omega
  | succ d ih =>
    rw [L]
    split
    · have := closePow (by omega : 4 ≤ t-n-5)
      have := linear (t-n-5) (by omega)
      omega
    · let k := (t-n-6)/2
      let l := t-n-6-k
      have hk := ih (n+1) k (by unfold k; omega)
      have hl := ih (n+1) l (by unfold l k; omega)
      have more := ih (n+1) (l+L d (n+1) l-1) (by unfold l k at *; omega)
      apply Nat.le_trans _ (firstTwo (g:=L d (n+1)) (by omega : 2 ≤ L d (n+1) k) l)
      unfold l k at *
      omega

theorem positive (d n t : Nat) (h : n+6 ≤ t) : 0 < L d n t := by
  cases d with
  | zero => rw [L]; have := atLeastTwice t; omega
  | succ d =>
    by_cases active : t < 6*(n+6)
    · rw [L,if_pos active]; have := atLeastTwice (t-n-5); omega
    · have := big (d+1) n t (by omega); omega

/-- Iterate from an explicit input to keep the arithmetic independent
of any search or optimization over histories. -/
def iterate (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => iterate f k (f x)

/-- The base is a rescaled diagonal Ackermann function. Each successor
iterates the previous function x times starting at x. -/
def G : Nat → Nat → Nat
  | 0 => fun x => ack (x/3) (x/3)
  | d+1 => fun x => iterate (G d) x x

private theorem along (l r t : Nat) : step (l+r) t ≤ run l (r+1) t := by
  induction r generalizing l with
  | zero => exact Nat.le_refl _
  | succ r ih =>
    rw [show l+(r+1)=l+1+r by omega,run]
    exact Nat.le_trans (ih (l+1)) (step_advances _ _)

private theorem diagonal {t : Nat} (ht : 36 ≤ t) :
    ack (t/3) (t/3) + 1 ≤ Cascade.close t - t := by
  let k := t/3
  have enough : k-3+1 ≤ top t := by unfold k top; omega
  have layer := Nat.le_trans (along 1 (k-3) t) (run_more 1 t enough)
  have rate : ack k k + (2*k-3) ≤ step (1+(k-3)) t := by
    rw [step,if_neg (by unfold k; omega),if_neg (by unfold k; omega)]
    rw [show 1+(k-3)+2=k by unfold k; omega]
    have := ack_mono_right k (show k ≤ t-(2*(1+(k-3))+2) by unfold k; omega)
    omega
  have topRun := Nat.le_trans rate layer
  rw [closeDouble]
  unfold k at *
  omega

private theorem bulk {g f : Nat → Nat} {a : Nat}
    (pos : ∀ t, a ≤ t → 1 ≤ g t)
    (step : ∀ t x, a ≤ t → x ≤ t → f x + 1 ≤ g t)
    (c k t x : Nat) (budget : a ≤ t) (small : x ≤ t) (enough : k ≤ c) :
    iterate f k x + c ≤ t + Amplify.series g c t := by
  induction c generalizing k t x with
  | zero =>
    have eq : k=0 := by omega
    rw [eq,iterate,Amplify.series]; omega
  | succ c ih =>
    have ht := pos t budget
    rw [Amplify.series]
    cases k with
    | zero =>
      have tail := ih 0 (t+g t-1) x (by omega) (by omega) (by omega)
      rw [iterate] at tail ⊢
      omega
    | succ k =>
      have head := step t x budget small
      have tail := ih k (t+g t-1) (f x) (by omega) (by omega) (by omega)
      rw [iterate]
      omega

/-- A large first tail raises the remaining tail budget above the next
activation threshold. At least x more blocks then pay for x iterations. -/
theorem dominatesAt (d n t x : Nat) (active : 6*(n+6) ≤ t) (small : x ≤ t) :
    G d x + 1 ≤ L d n t := by
  induction d generalizing n t x with
  | zero =>
    have mono : x/3 ≤ t/3 := by omega
    have low := Nat.le_trans (ack_mono mono (x/3)) (ack_mono_right (t/3) mono)
    have high := diagonal (by omega : 36 ≤ t)
    rw [G,L]
    exact Nat.le_trans (Nat.add_le_add_right low 1) high
  | succ d ih =>
    let k := (t-n-6)/2
    let l := t-n-6-k
    let g := L d (n+1)
    have hk : 4*k+2 ≤ g k := big d (n+1) k (by unfold k; omega)
    have hl : 4*l+2 ≤ g l := big d (n+1) l (by unfold l k; omega)
    have wide : t+1 ≤ g k := by unfold k at *; omega
    have room : l ≤ t := by unfold l k; omega
    have next : t+6 ≤ l+g l-1 := by unfold l k at *; omega
    obtain ⟨c,hc⟩ : ∃ c, g k=c+1 := ⟨g k-1,by omega⟩
    have tail := bulk (g:=g) (f:=G d) (a:=6*(n+1+6))
      (fun s hs => positive d (n+1) s (by omega)) (ih (n+1))
      c x (l+g l-1) x (by omega) (by omega) (by omega)
    rw [G,L,if_neg (by omega)]
    change iterate (G d) x x + 1 ≤ Amplify.series g (g k) l
    rw [hc,Amplify.series]
    omega

theorem dominates (d n t : Nat) (active : 6*(n+6) ≤ t) :
    G d t + 1 ≤ L d n t :=
  dominatesAt d n t t active (Nat.le_refl _)

#print axioms big
#print axioms dominates
end TreeThree.MarkerGrowth
