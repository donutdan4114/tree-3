import TreeThree.EightChainDefs

/-! A blue side can be accompanied by at most one chain in the replay.
The chain length recovers the old number of green leaves. -/
namespace TreeThree.EightChain
open NativeBranches FundingShapes EJ
open T5 (frame arms pair forkTop)
open Greens (gs)
open Shift (Payload Clean)
open ShiftReplay (Moves)
open MixedOrder (Fits main larger frameEnter frameMatch)
open EightGreen (shortMatch armLimit noTag)
open Small (E)

variable {w X Y A : Bi} {n m k : Nat} {xs : Fin n → Bi} {ys : Fin m → Bi}

theorem clear (n : Nat) (i) : ¬ Has (runs n i) := EChain.blue_not_stem _ _

theorem blueMatch (p : Payload w) (ok : Clean Y ∨ Y = unary B w)
    (e : Enters (frame (unary B w) xs) (frame (unary B w) (arms Y (runs m)))) :
    Fits xs (arms Y (runs m)) := by
  apply shortMatch p.size _ e
  apply armLimit (clear m)
  rcases ok with c|rfl
  · exact fun cmp => (c.avoid p cmp).elim
  exact id

theorem blueNotPure (p : Payload w) (b : Has X) (pureY : ∀ j, ¬ Has (ys j)) :
    ¬ Enters (frame (unary B w) (arms X xs)) (frame (unary B w) ys) := by
  intro e
  obtain ⟨f,_,sub⟩ := frameMatch p.size (noTag pureY) e
  exact pureY (f 0) (into b (sub 0))

theorem blueDelete (b : Has X) (cmp : Fits (arms X xs) (arms Y (runs m))) :
    Fits xs (runs m) :=
  MixedOrder.cancel (ShiftOrder.changeSide b (clear m) cmp (EChain.self (leaf B)))

theorem runsLe (e : Fits (runs n) (runs m)) : n ≤ m := by
  by_cases a : n = 0
  · omega
  have le : min n 1 ≤ min m 1 := e.le
  obtain ⟨f,_,sub⟩ := e
  have cmp := EChain.mono (sub ⟨0,by omega⟩)
  simp only [runs,EChain.stemSize] at cmp
  omega

theorem blueReflect (p : Payload w) (b : Has X) (ok : Clean Y ∨ Y = unary B w)
    (e : Enters (frame (unary B w) (arms X (runs n))) (frame (unary B w) (arms Y (runs m)))) :
    Enters (frame (unary B w) (arms X (gs n))) (frame (unary B w) (arms Y (gs m))) := by
  have fit := blueMatch p ok e
  have le := runsLe (blueDelete b fit)
  have cmp := ShiftOrder.head b (clear m) fit
  apply frameEnter
  refine ⟨Fin.castLE (Nat.succ_le_succ le),fun _ _ eq => Fin.ext (congrArg (Fin.val (n:=m+1)) eq),?_⟩
  intro i
  cases i using Fin.cases with
  | zero => exact cmp
  | succ i => exact EChain.self _

theorem lowBlue (b : Has A)
    (e : Enters (unary C A) (frame (unary B w) (arms Y (runs m)))) :
    Enters A (frame (unary B w) (arms Y (gs m))) := by
  have one : ∃ i, Enters A (arms (unary B w) (arms Y (runs m)) i) := by
    rcases (constructorLaw ..).mp e with ⟨_,f,_,sub⟩|⟨i,dive⟩
    · exact ⟨f 0,sub 0⟩
    exact ⟨i,into (SevenArms.up _) dive⟩
  obtain ⟨i,h⟩ := one
  cases i using Fin.cases with
  | zero => exact into h (main _)
  | succ j =>
    cases j using Fin.cases with
    | zero => exact into h (rootChild (a:=arms (unary B w) (arms Y (gs m))) 1)
    | succ j => exact (clear m j (into b h)).elim

def split (z : Bi) := frame z (arms (leaf B) (fun _ : Fin 1 => forkTop))

theorem blueAvoid (p : Payload w) (ok : Clean Y ∨ Y = unary B w) (m : Nat) :
    ¬ Enters (EightCover.shape (unary B w) .bgg) (frame (unary B w) (arms Y (runs m))) ∧
    ¬ Enters (split (unary B w)) (frame (unary B w) (arms Y (runs m))) := by
  constructor
  · intro e
    have le : 3 ≤ min m 1 + 1 := (blueMatch p ok e).le
    omega
  intro e
  have fit := blueDelete (X:=leaf B) (EChain.self _) (blueMatch p ok e)
  obtain ⟨f,_,sub⟩ := fit
  exact EJPrelude.noStem (by decide : 1 < 2) (m-1) (sub 0)

theorem blueValid {u v : Small.Bi} (r : Shift.Order u v w) (b : Has X)
    (ok : Clean X ∨ X = unary B w) (n : Nat) :
    Moves u v w (real (frame (unary B w) (arms X (runs n)))) := by
  rcases ok with c|rfl
  · exact ShiftGood.valid r (.side _ (clear n) X b c)
  exact ShiftGood.valid r (.twin _ (clear n))

theorem costArm (p : Payload w) (X : Bi) (xs : Fin n → Bi) :
    (frame (unary B w) (arms X xs)).nodes.length =
      (frame (unary B w) xs).nodes.length + X.nodes.length := by
  rw [T5.frameSize p.size,T5.frameSize p.size]
  simp [List.finRange,List.ofFn_succ,Function.comp_def]
  omega

theorem plainSize (p : Payload w) (n : Nat) :
    (frame (unary B w) (gs n)).nodes.length = 5+n := by
  rw [T5.frameSize p.size]
  simp [gs,show (leaf C).nodes.length=1 from rfl]

theorem runSize (p : Payload w) (n : Nat) :
    (frame (unary B w) (runs n)).nodes.length = 5+n := by
  rw [T5.frameSize p.size]
  simp [runs,EChain.stemSize]
  cases n with
  | zero => rfl
  | succ n =>
    rw [Nat.min_eq_right (by omega : 1 ≤ n+1)]
    simp

theorem blueSize (p : Payload w) (X : Bi) (n : Nat) :
    (frame (unary B w) (arms X (runs n))).nodes.length =
      (frame (unary B w) (arms X (gs n))).nodes.length := by
  rw [costArm p,costArm p,plainSize p,runSize p]

end TreeThree.EightChain
