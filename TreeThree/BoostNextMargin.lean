import TreeThree.BoostNextDiagonal

/-! Comparison in terms of the entire preceding bound, including
its one-colour ending. -/
namespace TreeThree.BoostNext
open GoucherRuns (weak weakGrow)
open SafeGrowth (gain funds gainMono gainWeak last iterSteps iterMono jumpReach)
open MarkerGrowth (iterate)

theorem around {n : Nat} (lo : 20 ≤ n) (x : Nat) :
    iterate (power n x) x x ≤ diag n (x+1) := by
  have large := diagBig lo x
  have s := (sound lo x).1
  have mon := (sound lo x).2
  have one : x ≤ power n x n := by change x ≤ diag n x; omega
  have a := iterMono (g:=power n x) (fun e => mon e) x one
  have b : x+1 ≤ pay n x n := by
    have e := forward s lo (show 1 ≤ n by omega)
    change diag n x ≤ pay n x n at e
    omega
  have c := forward s lo b
  have y := iterSteps (x:=0) (up lo x) (show 3≤n by omega)
  rw [diag,step]
  have cap : iterate (power n x) x (power n x n) ≤ pay n x (pay n x n) := by
    rw [show x+1=Nat.succ x from rfl,iterate] at c
    exact c
  exact a.trans (cap.trans y)

theorem offset {n x k : Nat} (lo : 20 ≤ n) (big : 20 ≤ x) (extra : k ≤ x) :
    k+x + weak (k+x) < SafeGrowth.jump n x := by
  have g := funds big
  have h := gainMono (show k+x ≤ gain x by omega)
  have w := gainWeak (k+x) (by omega)
  have sz := weakGrow (k+x)
  have f := funds (show 20 ≤ gain (gain x) by omega)
  have r : gain (gain (gain x)) ≤ SafeGrowth.jump n x :=
    jumpReach lo (by omega) (k:=3) (d:=1) (by decide)
  omega

theorem margin {n k r d : Nat} (lo : 249 ≤ n) (budget : k ≤ 19*r+25)
    (steps : r+2 ≤ 18*(d-1)) :
    let y := k + iterate (SafeGrowth.jump n) r n
    y + weak y + 1 < iterate (jump n) (d-1) n := by
  have large : 20 ≤ n := by omega
  let x := iterate (SafeGrowth.jump n) r n
  have size : n+20*r ≤ x := by
    have e := gainSteps (sound large 1).1 large r
    rw [one] at e
    exact e
  have cap := offset (n:=n) large (x:=x) (k:=k) (by omega) (by omega)
  have bound := compare large (d-1)
  let z := SafeGrowth.jump n x
  have hi : 20 ≤ z := by unfold z; omega
  have m := (gainSteps (sound large 1).1 hi 1)
  rw [one] at m
  change z+20 ≤ SafeGrowth.jump n z at m
  have f := forward (sound large 1).1 large steps
  rw [one] at f
  have up := f.trans bound
  rw [show r+2=r+1+1 from rfl,last,last _ r] at up
  change SafeGrowth.jump n z ≤ _ at up
  change k+x+weak (k+x)+1 < _
  change k+x+weak (k+x)<z at cap
  exact Nat.lt_of_lt_of_le (by omega) up

#print axioms around
#print axioms margin
end TreeThree.BoostNext
