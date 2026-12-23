import TreeThree.CapPeel

/-! Each four extra vertices at the start of the binary phase pay for
another complete endgame. Invert these endgames in reverse order. -/
namespace TreeThree.CapIter
open Bracket (score)
open MarkerGrowth (iterate)
open CombReplay (tower)
open ExtraCap (credit refined)
open BinarySplit (v)
open FriedmanOrderBridge (TREE)

def advance (a : Nat) := score a + 5
def undo (b : Nat) := Bracket.last (b-5)
def cap (k : Nat) := iterate undo k FourLabels.top
def ceiling (k : Nat) := score (cap k)

/-- One round begins at x, and builds x towers in succession. -/
def diagonal (x : Nat) := iterate tower x x

theorem start : 10 ≤ TREEn.u 0 := ScoreGrowth.start.trans BoostWindow.floorU

theorem inverse {a b : Nat} (fit : 10 ≤ a) (h : advance a ≤ b) : a ≤ undo b := by
  unfold advance at h
  have := Bracket.grows a
  exact (Bracket.inverse (by omega : 7 ≤ b-5) a).mp (by omega)

theorem recover {a b : Nat} (fit : 10 ≤ a) (k : Nat) (h : iterate advance k a ≤ b) :
    a ≤ iterate undo k b ∧ iterate advance k (iterate undo k b) ≤ b := by
  induction k generalizing b with
  | zero => exact ⟨h,le_rfl⟩
  | succ k ih =>
    rw [SafeGrowth.last] at h
    have lo : 10 ≤ iterate advance k a := by
      have u := GoucherRuns.iterGrow advance (fun x => by
        unfold advance; have := Bracket.grows x; omega) k a
      omega
    have inv := inverse lo h
    obtain ⟨lower,upper⟩ := ih inv
    rw [iterate,SafeGrowth.last]
    refine ⟨lower,?_⟩
    have room : 7 ≤ b-5 := by
      change score (iterate advance k a) + 5 ≤ b at h
      have := Bracket.grows (iterate advance k a)
      omega
    have bound := (Bracket.inverse room _).mpr upper
    change score (iterate advance k (iterate undo k (undo b))) + 5 ≤ b
    omega

theorem paid (k : Nat) :
    iterate advance k (TREEn.u 0) ≤ LowFork.finish (v 0 + 4*k) := by
  induction k with
  | zero => rw [iterate,Nat.mul_zero,Nat.add_zero,LowFork.atV]
  | succ k ih =>
    have fit : 6 ≤ LowFork.finish (v 0 + 4*k) := by
      have u := GoucherRuns.iterGrow advance (fun x => by
        unfold advance; have := Bracket.grows x; omega) k (TREEn.u 0)
      have := start
      omega
    rw [SafeGrowth.last,Nat.mul_succ,←Nat.add_assoc]
    exact (Nat.add_le_add_right (Bracket.mono ih) 5).trans (CapPeel.step fit)

private theorem towerUp (x : Nat) : x < tower x := by
  have := TowerResidues.grow x
  omega

theorem diagonalMono : Monotone diagonal := by
  intro a b h
  have mono {x y : Nat} (l : x ≤ y) : tower x ≤ tower y := by
    rcases Nat.eq_or_lt_of_le l with rfl|lt
    · exact le_rfl
    exact (TREEnDigits.towerStrict lt).le
  exact (SafeGrowth.iterMono mono a h).trans (SafeGrowth.iterSteps towerUp h)

theorem diagonalUp (x : Nat) : x ≤ diagonal x := by
  have g := GoucherRuns.iterGrow tower towerUp x x
  unfold diagonal
  omega

private def next (a : Nat) := score a + 1

theorem jump {a : Nat} (fit : 10 ≤ a) :
    diagonal (score a) < score (score a + 1) := by
  have h := ClockMath.closeLarge a
  rw [←ExtraCap.scoreClose (by omega)] at h
  exact ScoreGrowth.many fit (by omega)

private theorem room {a b : Nat} (fit : 10 ≤ a) (lt : a < b) :
    a + score a < score b := by
  have double (n : Nat) : 2*n ≤ tower n := by
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      have e : n+1 < 2^(n+1) := Nat.lt_two_pow_self
      have f := Nat.pow_le_pow_right (by decide : 0 < 2) (TowerResidues.grow n)
      rw [show n+2=n+1+1 by omega,Nat.pow_succ] at f
      rw [tower]
      omega
  have := Bracket.grows a
  have := double (score a)
  have := ScoreGrowth.jump fit lt
  omega

private theorem track {a : Nat} (fit : 10 ≤ a) (k : Nat) :
    a ≤ iterate next k a ∧
    iterate diagonal k (score a) ≤ score (iterate next k a) ∧
    iterate next k a ≤ iterate advance k a := by
  induction k with
  | zero => exact ⟨le_rfl,le_rfl,le_rfl⟩
  | succ k ih =>
    rw [SafeGrowth.last,SafeGrowth.last,SafeGrowth.last]
    obtain ⟨g,h,i⟩ := ih
    exact ⟨g.trans ((Bracket.grows _).trans (Nat.le_succ _)),
      (diagonalMono h).trans (jump (fit.trans g)).le,
      Nat.add_le_add (Bracket.mono i) (by decide : 1 ≤ 5)⟩

private theorem slack {a : Nat} (fit : 10 ≤ a) (k : Nat) :
    iterate next (k+2) a + a < iterate advance (k+2) a := by
  have step : iterate next (k+1) a < iterate advance (k+1) a := by
    rw [SafeGrowth.last,SafeGrowth.last]
    have := Bracket.mono (track fit k).2.2
    change score (iterate next k a)+1 < score (iterate advance k a)+5
    omega
  have g := (track fit (k+1)).1
  have := room (fit.trans g) step
  rw [SafeGrowth.last next (k+1),SafeGrowth.last advance (k+1)]
  change score (iterate next (k+1) a) + 1 + a < score (iterate advance (k+1) a) + 5
  omega

theorem compare {k : Nat} (n : 2 ≤ k)
    (h : iterate advance k (TREEn.u 0) ≤ FourLabels.top) :
    TREEn.u 0 ≤ cap k ∧ cap k < refined ∧ TREE 3 ≤ ceiling k ∧
    iterate diagonal k (ceiling k) < score refined := by
  obtain ⟨lo,hi⟩ := recover start k h
  change TREEn.u 0 ≤ cap k at lo
  change iterate advance k (cap k) ≤ FourLabels.top at hi
  have good := start.trans lo
  have slack' : iterate next k (cap k) + cap k < iterate advance k (cap k) := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le n
    rw [Nat.add_comm 2 m] at good ⊢
    exact slack good m
  obtain ⟨g,i,_⟩ := track good k
  have c := CapPeel.credit_le
  have le : iterate next k (cap k) < refined := by unfold refined; omega
  exact ⟨lo,g.trans_lt le,Bracket.formula.le.trans (Bracket.mono lo),
    i.trans_lt (Bracket.strict (by omega) le)⟩

theorem twice : TREEn.u 0 ≤ cap 2 ∧ cap 2 < refined ∧ TREE 3 ≤ ceiling 2 ∧
    diagonal (diagonal (ceiling 2)) < score refined :=
  compare (k:=2) (by decide) CapPeel.raw

#print axioms recover
#print axioms paid
#print axioms jump
#print axioms compare
#print axioms twice
end TreeThree.CapIter
