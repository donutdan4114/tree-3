import TreeThree.UpperGhost

/-! Use the full amplification of every delayed colour game. The
inverse is exact on the range relevant to the ceiling. -/
namespace TreeThree.UpperIter
open FriedmanOrderBridge (TREE)
open ClockMath (binary back binaryInv binaryLarge binaryMono)
open MarkerGrowth (iterate)
open Bracket (score)
open UpperGhost (P Y order)
open ShiftBounds (value)
open CapIter (diagonal)

def raise (x : Nat) := score (binary (x+6))
def undo (b : Nat) := back binary (Bracket.last b) - 6
def cap (k : Nat) := iterate undo k FourLabels.limit
def rounded (k : Nat) := score (Bracket.last (cap k))

noncomputable def tail (k : Nat) :=
  8+k + value P Y (DPrelude.green 2) (8+k) - 1

theorem start : 10 ≤ TREE 3 := by
  rw [Bracket.formula]
  exact CapIter.start.trans (Bracket.grows _)

theorem grow (x) : x+6 ≤ raise x :=
  (binaryLarge _).1.trans (Bracket.grows _)

theorem mono : Monotone raise :=
  fun _ _ h => Bracket.mono (binaryMono (Nat.add_le_add_right h _))

theorem many (k x) : x ≤ iterate raise k x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [SafeGrowth.last]
    exact ih.trans ((Nat.le_add_right _ _).trans (grow _))

theorem step (k) : raise (tail k) ≤ tail (k+1) := by
  have g := ShiftBounds.amplified (t:=8+k) order order (by omega)
  have lo := (binaryLarge (8+k+value P Y (DPrelude.green 2) (8+k)+5)).1
  rw [←ExtraCap.scoreClose (by omega)] at g
  unfold raise tail
  rw [←Nat.add_assoc,show 8+k+value P Y (DPrelude.green 2) (8+k)-1+6 =
    8+k+value P Y (DPrelude.green 2) (8+k)+5 by omega]
  omega

theorem history {k} (pos : 0 < k) : iterate raise k (TREE 3) ≤ tail k := by
  induction k,pos using Nat.le_induction with
  | base => exact Nat.le_sub_one_of_lt (ShiftBounds.score9 order)
  | succ k _ ih =>
    rw [SafeGrowth.last]
    exact (mono ih).trans (step k)

theorem recover {x b} (big : 10 ≤ x) (e : raise x ≤ b) :
    x ≤ undo b ∧ raise (undo b) ≤ b := by
  have lo : 7 ≤ b := by have := grow x; omega
  have aux (z : Nat) : raise z ≤ b ↔ z+6 ≤ back binary (Bracket.last b) :=
    (Bracket.inverse lo _).trans (binaryInv _ _)
  rw [aux] at e
  rw [aux]
  unfold undo
  omega

theorem recoverMany (k) {x b} (big : 10 ≤ x) (e : iterate raise k x ≤ b) :
    x ≤ iterate undo k b ∧ iterate raise k (iterate undo k b) ≤ b := by
  induction k generalizing b with
  | zero => exact ⟨e,le_rfl⟩
  | succ k ih =>
    rw [SafeGrowth.last] at e
    rw [SafeGrowth.last raise]
    obtain ⟨h,a⟩ := recover (big.trans (many k x)) e
    obtain ⟨l,r⟩ := ih h
    exact ⟨l,(mono r).trans a⟩

theorem bound {k} (pos : 0 < k) (pay : ∀ {h : Nat}, ExtraCap.Ready h →
    8+k + value P Y (DPrelude.green 2) (8+k) ≤ h) :
    TREE 3 ≤ cap k ∧ iterate raise k (cap k) ≤ FourLabels.limit := by
  have a := pay ExtraCap.three
  have b := pay ExtraCap.fork
  have c := pay ExtraCap.payload
  have d := pay ExtraCap.four
  have ceiling : tail k ≤ FourLabels.limit := by
    unfold tail FourLabels.limit PayloadBound.limit SingleCeiling.limit
    omega
  exact recoverMany k start ((history pos).trans ceiling)

theorem round {k} (hi : TREE 3 ≤ cap k) :
    TREE 3 ≤ rounded k ∧ rounded k ≤ cap k := by
  have lo := (show 7 ≤ 10 by decide).trans (start.trans hi)
  rw [Bracket.formula] at hi ⊢
  exact ⟨Bracket.mono ((Bracket.inverse lo _).mp hi),(Bracket.inverse lo _).mpr le_rfl⟩

theorem against {k x} (big : 10 ≤ x) (h : iterate raise (k+1) x ≤ FourLabels.limit) :
    iterate raise k x ≤ UpperGhost.top := by
  rw [SafeGrowth.last] at h
  exact (recover (big.trans (many k x)) h).1

theorem separation {k} (hi : TREE 3 ≤ cap (k+2))
    (le : iterate raise (k+2) (cap (k+2)) ≤ FourLabels.limit) :
    iterate raise (k+1) (rounded (k+2)) ≤ UpperGhost.rounded := by
  have old := against (start.trans hi) le
  have big := start.trans (UpperGhost.rounding.2.1.trans UpperGhost.rounding.2.2)
  have cmp (i : Nat) : iterate raise i (rounded (k+2)) ≤ iterate raise i (cap (k+2)) := by
    induction i with
    | zero => exact (round hi).2
    | succ i ih => rw [SafeGrowth.last,SafeGrowth.last raise i (cap _)]; exact mono ih
  have a := (cmp _).trans old
  rw [SafeGrowth.last] at a ⊢
  exact Bracket.mono ((Bracket.inverse (by omega : 7 ≤ UpperGhost.top) _).mp a)

theorem distance {k} (hi : TREE 3 ≤ cap k)
    (le : iterate raise k (cap k) ≤ FourLabels.limit) (pos : 2 ≤ k) :
    iterate raise (k-1) (rounded k) ≤ UpperGhost.rounded ∧
    iterate raise (k-2) (rounded k) + 6 ≤ UpperGhost.rounded ∧
    iterate binary (k-1) (rounded k) < UpperGhost.rounded ∧
    iterate diagonal (k-1) (rounded k) < UpperGhost.rounded := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' pos
  have a := separation hi le
  have prev := a
  rw [SafeGrowth.last] at prev
  let x := rounded (j+2)
  have big : 10 ≤ x := start.trans (round hi).1
  have compare (f : Nat → Nat) (m : Monotone f) (sm : ∀ y, 10 ≤ y → f y < raise y)
      (i : Nat) : iterate f (i+1) x < iterate raise (i+1) x := by
    induction i with
    | zero => exact sm _ big
    | succ i ih =>
      rw [SafeGrowth.last,SafeGrowth.last raise]
      exact (m ih.le).trans_lt (sm _ (big.trans (many _ x)))
  refine ⟨a,(grow _).trans prev, (compare binary binaryMono ?_ j).trans_le a,
    (compare diagonal CapIter.diagonalMono ?_ j).trans_le a⟩
  · intro y hy
    have g := ClockMath.closeLarge (binary (y+6))
    rw [←ExtraCap.scoreClose (by have := (binaryLarge (y+6)).1; omega)] at g
    have q := binaryMono (by omega : y ≤ y+6)
    have := (binaryLarge (y+6)).1
    unfold raise
    omega
  intro y hy
  have lt : y < binary (y+2) := (by omega : y < y+2).trans_le (binaryLarge _).1
  exact UpperGhost.track (by omega) lt 1

#print axioms bound
#print axioms distance
end TreeThree.UpperIter
