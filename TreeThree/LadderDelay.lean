import TreeThree.LadderSmall
import TreeThree.SafeBoost

/-! Arbitrarily wide obstructions. A one-colour game on a spare branch
pays for the universal obstruction associated with an entire tower of
turns. The first common term must occur later than that tower. -/
namespace TreeThree.Ladder
open TreeResearch GlobalExchange
open Small (E)
open DGoal (Eligible F L Safe)
open GoucherRuns (weak)
open Spine (twos)

theorem billBound [Width] (k : Nat) :
    (bill k).1 + (bill k).2 + 1 ≤ (2*width+10)^(k+1) := by
  induction k with
  | zero => rw [bill,Nat.pow_one]; simp
  | succ k ih =>
    have mul := Nat.mul_le_mul_left (2*width+10) ih
    rw [bill,Nat.pow_succ (2*width+10) (k+1),Nat.mul_comm ((2*width+10)^(k+1))]
    apply le_trans _ mul
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc]
    omega

private theorem largePow {h : Nat} (large : 8 ≤ h) : 2*h+10 ≤ 2^h := by
  induction h,large using Nat.le_induction with
  | base => decide
  | succ h lo ih => rw [Nat.pow_succ]; omega

def copies (h : Nat) := (2*h+10)^(h+4)
noncomputable def credit (n : Nat) := n + weak (n+9)

theorem payable {h t : Nat} (large : 8 ≤ h) (small : t ≤ h+1) :
    copies h*t + copies h ≤ 2^(2^(2^h)) := by
  have le := largePow large
  have d : h+5 ≤ 2^h := by omega
  have b : h*(h+5) ≤ 2^(2^h) := calc
    _ ≤ 2^h * 2^h := Nat.mul_le_mul (by omega) d
    _ = 2^(h+h) := (Nat.pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ = copies h * (t+1) := (Nat.mul_succ ..).symm
    _ ≤ (2*h+10)^(h+5) := by
      rw [Nat.pow_succ (2*h+10) (h+4)]
      exact Nat.mul_le_mul_left _ (by omega)
    _ ≤ (2^h)^(h+5) := Nat.pow_le_pow_left le _
    _ = 2^(h*(h+5)) := (Nat.pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) b

theorem available {m h : Nat} (lo : 12 ≤ m) (eq : h = twos (m+6)) :
    2^(2^(2^h)) ≤ credit m := by
  have q := BandTail.weakTower (m+9) (by omega)
  rw [twos,twos,twos,←eq] at q
  exact q.trans (Nat.le_add_left _ _)

def following (X : Small.Bi) := fun Y => Opening.after Small.hit OpeningHC.D Y ∧ ¬ E X Y

theorem penalty {m h t : Nat} {X : Small.Bi} (lo : 12 ≤ m) (fund : m ≤ peak 10 Safe)
    (eq : h = twos (m+6)) (a : Safe X) (size : X.n ≤ h) (clock : t ≤ h+1) :
    10+credit m + copies h*peak t (following X)
      ≤ min (DFour.residual F) (DFour.residual L) := by
  have paid : credit m ≤ peak 10 T5Wide.Open := SafeCredit.extend (t:=9) fund
  letI : Width := ⟨h⟩
  apply le_trans _ (T5Wide.wide paid)
  apply Nat.add_le_add_left
  have cap : (bill (h+2+1)).2 ≤ copies h := by
    have u := billBound (h+2+1)
    change _ ≤ copies h at u
    omega
  have big := Spine.taller (m+6)
  have room := (payable (h:=h) (by omega) clock).trans (available lo eq)
  refine replay cap (room.trans (Nat.le_add_left _ _)) (fun _ f => f.1) ?_
  intro T f e
  have cov := covers a (size.trans (Nat.le_add_right h 3))
  exact f.2 (ProfileTrees.law.trans cov
    (ProfileTrees.law.trans ((NativeBranches.exact ..).mp e) (DModel.original f.1).2))

theorem delay {m h : Nat} {p X : Small.Bi} {pre tail : List Small.Bi}
    (lo : 12 ≤ m) (fund : m ≤ peak 10 Safe) (eq : h = twos (m+6)) (side : p = F ∨ p = L)
    (opt : Phase.Best 5 (Eligible p) (pre ++ X :: tail)) (when : 5 + pre.length ≤ h) :
    ¬ Safe X := by
  intro a
  have play := (splitLegal opt.1).2.1
  have len := opt.2.2
  change (pre ++ X :: tail).length = DFour.residual p at len
  rw [List.length_append,List.length_cons] at len
  have small : X.n ≤ 5 + pre.length := play.1
  have cap := (peakSpec (5+pre.length+1) (following X)).2 tail play.2.2
    (fun T m => ⟨(opt.2.1 _ (List.mem_append_right _ (.tail _ m))).1,play.2.1 _ m⟩)
  have bad := penalty lo fund eq a (small.trans when) (Nat.add_le_add_right when 1)
  have pos : 0 < copies h := Nat.pow_pos (by omega)
  have ext := cap.trans (Nat.le_mul_of_pos_left _ pos)
  have large : h ≤ credit m := by
    have f := available lo eq
    have e : h < 2^h := Nat.lt_two_pow_self
    have d : 2^h < 2^(2^h) := Nat.lt_two_pow_self
    have b : 2^(2^h) < 2^(2^(2^h)) := Nat.lt_two_pow_self
    omega
  rcases side with rfl|rfl <;> omega

noncomputable def horizon := twos (peak 10 Safe + 6)
theorem enough : SafeBound.prior < peak 10 Safe := by
  have h := SafeBoost.amplified
  have le := SafeBoost.first
  unfold SafeBoost.early at le
  omega

theorem delayed {p X : Small.Bi} {pre tail : List Small.Bi} (side : p = F ∨ p = L)
    (opt : Phase.Best 5 (Eligible p) (pre ++ X :: tail)) (when : 5 + pre.length ≤ horizon) :
    ¬ Safe X :=
  delay (by have := enough; have := SafeBoost.priorSize; omega : 12 ≤ peak 10 Safe)
    (Nat.le_refl _) rfl side opt when

#print axioms billBound
#print axioms payable
#print axioms penalty
#print axioms delay
#print axioms delayed
end TreeThree.Ladder
