import TreeThree.GuardStart

/-! Count the guard branches down from K through two, with all k
height differences available at multiplicity k. Finally abandon the
guards and play the original line family with the accumulated input. -/
namespace TreeThree.Guard
open GoucherRuns Band

variable {x k t n m : Nat}

noncomputable def rounds : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => rounds n (wave (n+2) x)

theorem roundsGain (n x : Nat) (lo : 2 ≤ x) : x ≤ rounds n x := by
  induction n generalizing x with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have h := waveGain (n+2) x lo
    exact h.trans (ih _ (lo.trans h))

private def Pool (k : Nat) := Tagged (fun u => u.k≤k)
private def Fixed (k : Nat) := Tagged (fun u => u.k=k)

private theorem prepend (a : Play (Fixed (k+1)) t n) (b : Play (Pool k) (t+n) m) :
    Play (Pool (k+1)) t (n+m) :=
  join a b (fun h => h.le) (fun h => h.trans (Nat.le_succ _))
    (fun h g e => by have := e.1; omega)

private theorem descend (n x t : Nat) (lo : 16 ≤ x) (le : n+2 ≤ x) (fit : 2*weak x ≤ t) :
    Play (Pool (n+2)) t (2*weak (rounds (n+1) x)) := by
  induction n generalizing x t with
  | zero =>
    exact (wavePlay (by decide : 2≤2) lo le fit).weaken
      (widen (fun h => h.le)) (Nat.le_refl _)
  | succ n ih =>
    have h := waveGain (n+3) x (by omega)
    have a := wavePlay (by omega : 2≤n+3) lo le fit
    have b := ih (wave (n+3) x) (t+2*weak (wave (n+3) x)) (by omega) (by omega) (by omega)
    exact (prepend a b).weaken (fun h => h) (Nat.le_add_left _ _)

private theorem zeros (two : 2≤k) (fit : 2*k ≤ t) (h : Play Line (t-2*k) n) :
    Play (Fixed k) t n := by
  let u : Tag := ⟨k,fun _ => 0,0,two,fun _ => Nat.le_refl _⟩
  have fee : u.fee=2*k := Nat.mul_comm k 2
  exact one (u:=u) (P:=fun v => v.k=k) rfl (fee.le.trans fit) (by rw [fee]; exact h)

private theorem tiny (two : 2≤k) (fit : 2*k+x+4 ≤ t) : Play (Fixed k) t (2*weak x) :=
  zeros two (by omega) ((bottomPlay x _ (by omega)).weaken
    (fun h => bottomGood.1 h) (Nat.le_refl _))

noncomputable def past := 2*weak (AfterBand.rounds AfterBand.rank AfterBand.spare) +
  2*weak (AfterBand.sweep AfterBand.rank (AfterBand.rounds AfterBand.rank AfterBand.spare))

theorem pastEq : AfterBand.count = 7+f 6+past := by
  unfold AfterBand.count AfterBand.countAt past
  omega

private theorem replay (fit : 2*k+8+f 6 ≤ t) (two : 2≤k) : Play (Fixed k) t past := by
  obtain ⟨rank,cost⟩ := AfterBand.fits
  have big := AfterBand.minimum
  exact zeros two (by omega)
    (AfterBand.finish (m:=AfterBand.spare) rank (by omega) (by omega))

noncomputable def result := rounds (K-1) seed
noncomputable def length := 2*L + (past + (2*weak AfterBand.count +
  (2*weak seed + 2*weak result))) + 2*weak (wave 0 result)

theorem seedSize : 16 ≤ seed ∧ K ≤ seed := by
  obtain ⟨a,b,c,d,e⟩ := large
  unfold seed; omega

theorem finish (fit : 6+q+L ≤ t) : Play Safe t length := by
  obtain ⟨a,b,c,d,e⟩ := large
  have old := pastEq
  have first : Play (Fixed (K+4)) t (2*L) := tiny (x:=q) (by omega) (by omega)
  have second := replay (k:=K+3) (t:=t+2*L) (by omega) (by omega)
  have third := tiny (k:=K+2) (x:=AfterBand.count) (t:=t+2*L+past) (by omega) (by omega)
  have fourth := tiny (k:=K+1) (x:=seed) (t:=t+2*L+past+2*weak AfterBand.count)
    (by omega) (by unfold seed prior; omega)
  obtain ⟨lo,le⟩ := seedSize
  have loop : Play (Pool K) (t+2*L+past+2*weak AfterBand.count+2*weak seed) (2*weak result) := by
    have h := descend (K-2) seed (t+2*L+past+2*weak AfterBand.count+2*weak seed)
      lo (by omega) (by omega)
    rw [show K-2+2=K by omega,show K-2+1=K-1 by omega] at h
    exact h
  have all := prepend first (prepend second (prepend third (prepend fourth loop)))
  have high : seed ≤ result := roundsGain _ _ (by omega)
  have funds := room (lo.trans high) (Nat.zero_le _)
  exact release all (plain (lo.trans high) (by omega))

#print axioms finish
end TreeThree.Guard
