import TreeThree.DiagonalNextPlay

/-! A quantitative comparison with the whole earlier guarantee. -/
namespace TreeThree.DiagonalNext
open SafeGrowth (gain gainMono gainWeak funds last plus iterSteps iterMono)
open GoucherRuns (weak weakGrow)
open BoostNext (gainSteps forward)
open MarkerGrowth (iterate)

variable {n x k : Nat}

theorem around (lo : 20 ≤ n) (x : Nat) :
    iterate (family n x) x x ≤ diag n (family n) (x+1) := by
  have large := big (chain lo) lo x
  have s := (chain lo).1 x
  have one : x ≤ family n x n := by change x ≤ diag n (family n) x; omega
  have a := iterMono (g:=family n x) (fun e => s.2 e) x one
  have b : x+1 ≤ bill n (family n x) n := by
    have e := forward s.1 lo (show 1 ≤ n by omega)
    change diag n (family n) x ≤ bill n (family n x) n at e
    omega
  have c := forward s.1 lo b
  have y := iterSteps (x:=0) (up s lo) (show 3≤n by omega)
  have cap : iterate (family n x) x (family n x n) ≤ bill n (family n x) (bill n (family n x) n) := by
    rw [show x+1=Nat.succ x from rfl,iterate] at c
    exact c
  have h : iterate (family n x) x x ≤ level n x 1 n := a.trans (cap.trans y)
  exact h.trans ((forward ((rowSound lo x).1 1).1 lo (by decide : 1 ≤ 18)).trans
    (raises (rowSound lo x) lo lo))

theorem compare (lo : 20 ≤ n) (d : Nat) :
    iterate (BoostNext.jump n) (18*d) n ≤ iterate (super n) d n := by
  rw [← old]
  induction d with
  | zero => rw [Nat.mul_zero,iterate,iterate]
  | succ d ih =>
    have s := (chain lo).1 1
    have := gainSteps s.1 lo (18*d)
    rw [Nat.mul_succ,plus,last (super n)]
    exact (iterMono (g:=family n 1) (fun e => s.2 e) 18 ih).trans (raises (chain lo) lo (by omega))

theorem offset (lo : 20 ≤ n) (big : 20 ≤ x) (extra : k ≤ x) :
    k+x + weak (k+x) < BoostNext.jump n x := by
  have g := funds big
  have h := gainMono (show k+x ≤ gain x by omega)
  have w := gainWeak (k+x) (by omega)
  have sz := weakGrow (k+x)
  have f := funds (show 20 ≤ gain (gain x) by omega)
  have r : gain (gain (gain x)) ≤ BoostNext.jump n x := by
    rw [←old]
    exact (forward ((chain lo).1 0).1 big (by decide : 3 ≤ 18)).trans ((chain lo).2 0 x big)
  omega

theorem margin {r d : Nat} (lo : 249 ≤ n) (budget : k ≤ 29*r+35)
    (steps : r+2 ≤ 18*(d-1)) :
    let y := k + iterate (BoostNext.jump n) r n
    y + weak y + 1 < iterate (super n) (d-1) n := by
  have large : 20 ≤ n := by omega
  let x := iterate (BoostNext.jump n) r n
  have size : n+20*(18*r) ≤ x := BoostNext.long large r
  have cap := offset (n:=n) large (x:=x) (k:=k) (by omega) (by omega)
  have bound := compare large (d-1)
  let z := BoostNext.jump n x
  have hi : 20 ≤ z := by unfold z; omega
  have m := gainSteps ((chain large).1 1).1 hi 1
  rw [old] at m
  change z+20 ≤ BoostNext.jump n z at m
  have f := forward ((chain large).1 1).1 large steps
  rw [old] at f
  have up := f.trans bound
  rw [show r+2=r+1+1 from rfl,last,last _ r] at up
  change BoostNext.jump n z ≤ _ at up
  change k+x+weak (k+x)+1 < _
  change k+x+weak (k+x)<z at cap
  exact Nat.lt_of_lt_of_le (by omega) up

end TreeThree.DiagonalNext
