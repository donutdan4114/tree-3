import TowerResidues

namespace DecimalSuffix
open CombReplay (tower)
open TowerResidues

/-- Fuel counts exponent bits. All modular multiplications reduce before the next one. -/
def fast (m : Nat) : Nat → Nat → Nat
  | 0,_ => 1%m
  | f+1,e =>
    let a := fast m f (e/2)
    ((a*a%m)*(if e%2=0 then 1 else 2))%m

theorem fastCorrect (m f e : Nat) (small : e<2^f) : fast m f e=2^e%m := by
  induction f generalizing e with
  | zero =>
    have : e=0 := by simp at small; omega
    subst e; rfl
  | succ f ih =>
    have half : e/2<2^f := by rw [Nat.pow_succ] at small; omega
    simp only [fast,ih _ half]
    have square : 2^(e/2)%m * (2^(e/2)%m)%m=2^(e/2+e/2)%m := by
      rw [Nat.pow_add,←Nat.mul_mod]
    rw [square]
    by_cases ev : e%2=0
    · rw [if_pos ev,Nat.mul_one,Nat.mod_mod,show e/2+e/2=e by omega]
    · have step : (2^(e/2+e/2)%m)*2%m=2^(e/2+e/2+1)%m := by
        rw [Nat.pow_succ,Nat.mul_mod (2^(e/2+e/2)%m),Nat.mod_mod,←Nat.mul_mod]
      rw [if_neg ev,step,show e/2+e/2+1=e by omega]

abbrev StableAt (h m r : Nat) := ∀ n, tower (n+h)%m=r

theorem lift {h p r : Nat} (prev : StableAt h p r) (m a y s : Nat)
    (bound : a≤h+2) (lower : a≤y) (repr : y%p=r)
    (bits : a+p<2^80 ∧ a<2^80 ∧ y<2^80)
    (period : fast m 80 (a+p)=fast m 80 a) (output : fast m 80 y=s) :
    StableAt (h+1) m s := by
  rw [fastCorrect _ _ _ bits.1,fastCorrect _ _ _ bits.2.1] at period
  rw [fastCorrect _ _ _ bits.2.2] at output
  intro n
  change 2^(tower (n+h))%m=s
  exact (reduce period (by have := grow (n+h); omega) lower ((prev n).trans repr.symm)).trans output

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem seed : StableAt 0 1 0 := fun _ => Nat.mod_one _
private theorem level1 : StableAt 1 4 0 :=
  lift seed 4 2 2 0 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem level2 : StableAt 2 20 16 :=
  lift level1 20 2 4 16 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem level3 : StableAt 3 100 36 :=
  lift level2 100 2 16 36 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem level4 : StableAt 4 500 236 :=
  lift level3 500 2 36 236 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem level5 : StableAt 5 2500 1236 :=
  lift level4 2500 2 236 1236 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem level6 : StableAt 6 12500 11236 :=
  lift level5 12500 2 1236 11236 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem level7 : StableAt 7 62500 11236 :=
  lift level6 62500 2 11236 11236 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem level8 : StableAt 8 312500 136236 :=
  lift level7 312500 2 11236 136236 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem level9 : StableAt 9 1562500 136236 :=
  lift level8 1562500 2 136236 136236 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem level10 : StableAt 10 7812500 3261236 :=
  lift level9 7812500 2 136236 3261236 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem level11 : StableAt 11 39062500 34511236 :=
  lift level10 39062500 2 3261236 34511236 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem level12 : StableAt 12 195312500 112636236 :=
  lift level11 195312500 2 34511236 112636236 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem level13 : StableAt 13 976562500 893886236 :=
  lift level12 976562500 2 112636236 893886236 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem level14 : StableAt 14 4882812500 1870448736 :=
  lift level13 4882812500 2 893886236 1870448736 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem level15 : StableAt 15 24414062500 11636073736 :=
  lift level14 24414062500 2 1870448736 11636073736 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem level16 : StableAt 16 122070312500 36050136236 :=
  lift level15 122070312500 2 11636073736 36050136236 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem level17 : StableAt 17 610351562500 280190761236 :=
  lift level16 610351562500 2 36050136236 280190761236 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem level18 : StableAt 18 3051757812500 2721597011236 :=
  lift level17 3051757812500 2 280190761236 2721597011236 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem level19 : StableAt 19 15258789062500 8825112636236 :=
  lift level18 15258789062500 2 2721597011236 8825112636236 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem level20 : StableAt 20 76293945312500 39342690761236 :=
  lift level19 76293945312500 2 8825112636236 39342690761236 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem level21 : StableAt 21 100000000000000000000 98615075353432948736 :=
  lift level20 100000000000000000000 20 39342690761236 98615075353432948736 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem twenty (n : Nat) (height : 21≤n) : last n%10^20=94460301413731794943 := by
  have eq := level21 (n-21)
  rw [show n-21+21=n by omega] at eq
  have eq' : tower n%10^20=98615075353432948736%10^20 := eq
  exact (sameLast (by have := grow n; omega) (by decide) eq').trans (by decide)

#print axioms twenty
end DecimalSuffix
