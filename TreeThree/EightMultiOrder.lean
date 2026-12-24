import TreeThree.EightMultiBase

/-! Reflect comparisons inside each family of multiple side arms.
With a GB prohibition, the number of blue leaves records the tag's
size. In the other cases a new BG arm cannot be swallowed by a dive. -/

namespace TreeThree.Eight.Multi
open NativeBranches FundingShapes EJ
open EightCover (Candidate)
open T5 (arms frame)
open Shift (Clean Payload)
open EChain (tag)

variable {w A X Y : Bi} {u : Candidate} {n : Nat} {xs : Fin n → Bi}

open DModel (raw view)
open Small (E)
open T5 (Setup Good)
open MixedOrder (Fits frameEnter)

private theorem form {p q : Small.Bi} {a y : Bi}
    (s : Setup p q a (unary B w) y) (ok : ∀ {T}, Clean T → Good a T)
    (side : TagSide w (some X)) :
    Same X (leaf B) ∨ ∃ U, Same X (unary B U) ∧ ¬ Has U ∧ ¬ E p (real (unary B U)) := by
  have g : Good a X := side.2.2.elim ok (fun eq => eq.symm ▸ s.tag)
  have h := T5Short.eligible s side.1 g
  have a := (NativeBranches.exact ..).mpr (DModel.original h.1).1
  have b := (NativeBranches.exact ..).mpr (DModel.original h.1).2
  generalize view (real X) = x at a b
  cases x with
  | bare => exact .inl ⟨a,b⟩
  | blue U only =>
    exact .inr ⟨U,⟨a,b⟩,only,fun e => h.2 (ProfileTrees.law.trans e ((NativeBranches.exact ..).mp b))⟩
  | one xs =>
    rw [raw] at a b
    obtain ⟨i,sub⟩ := hasNode.mp (into side.1 a)
    exact (side.2.1 (into (SevenArms.rise (xs:=fun j => raw (xs j)) (i:=i) sub) b)).elim

private theorem plus (X : Bi) : (unary B X).nodes.length = X.nodes.length + 1 := by
  rw [unary,GoucherSize.sizeGraft]
  simp [List.finRange,List.ofFn_succ]
  omega

private theorem tagOrder {p q : Small.Bi} {a y : Bi}
    (s : Setup p q a (unary B w) y) (which : p = DGoal.F ∨ p = DGoal.L)
    (ok : ∀ {T}, Clean T → Good a T) (x : TagSide w (some X)) (z : TagSide w (some Y))
    (le : X.nodes.length ≤ Y.nodes.length) : Enters X Y := by
  rcases form s ok x with h|⟨U,h,cu,au⟩
  · exact into h.1 z.1
  rcases form s ok z with k|⟨V,k,cv,av⟩
  · exact into (SevenArms.rev x.1 (Nat.le_antisymm (EChain.mono x.1)
      (le.trans (EChain.mono k.1)))) z.1
  have l := (EChain.mono h.2).trans (le.trans (EChain.mono k.1))
  rw [plus,plus] at l
  exact into h.1 (into (Ladder.liftBlue (PayloadOrder.reflect which cu cv au av
    (Nat.le_of_succ_le_succ l))) k.2)

private theorem order (p : Payload w) (x : TagSide w (some X)) (y : TagSide w (some Y))
    (le : X.nodes.length ≤ Y.nodes.length) : Enters X Y := by
  rcases p with rfl|rfl
  · exact tagOrder T5.chain (.inl rfl) (fun c => c.1) x y le
  exact tagOrder T5.stars (.inr rfl) (fun c => c.2) x y le

variable {k : Nat} {ys : Fin k → Bi}

private theorem bunchMatch {x y : Option Bi} (clear : ∀ i, ¬ Has (ys i))
    (e : Enters (frame (bunch x) xs) (frame (bunch y) ys)) :
    Fits (arms (bunch x) xs) (arms (bunch y) ys) := by
  rcases (constructorLaw ..).mp e with ⟨_,f,inj,sub⟩|⟨i,d⟩
  · exact ⟨f,fun {_ _} => inj _ _,sub⟩
  cases i using Fin.cases with
  | zero =>
    have h : ¬ Enters (bunch x) (leaf B) := by
      intro hit
      have l : (bunch x).nodes.length ≤ 1 := EChain.mono hit
      rw [bunchSize] at l
      omega
    rcases (constructorLaw ..).mp (show Enters (frame (bunch x) xs) (bunch y) from d) with
      ⟨_,_,_,sub⟩|⟨_,dive⟩
    · exact (h (sub 0)).elim
    exact (h (into (MixedOrder.main _) dive)).elim
  | succ j => exact (clear j (into (marked x) (into (MixedOrder.main _) d))).elim

private theorem gbOrder {x y : Option Bi} (p : Payload w)
    {cx : ∀ i, ¬ Has (xs i)} {cy : ∀ i, ¬ Has (ys i)}
    {ox : TagSide w x} {oy : TagSide w y}
    (e : Enters (frame (bunch x) xs) (frame (bunch y) ys)) :
    Enters (orig (.gb xs cx x ox)) (orig (.gb ys cy y oy)) := by
  have fit := bunchMatch cy e
  have le := EChain.mono (ShiftOrder.head (marked x) cy fit)
  rw [bunchSize,bunchSize] at le
  have basic : Fits xs ys := MixedOrder.cancel
    (ShiftOrder.changeSide (marked x) cy fit (EChain.self (leaf B)))
  cases x with
  | none =>
    cases y with
    | none => exact frameEnter basic _
    | some Y => exact frameEnter (ShiftOrder.skip basic _) _
  | some X =>
    cases y with
    | none =>
      have pos : 0 < X.nodes.length := List.length_pos_of_mem X.root
      rw [charge,charge] at le
      omega
    | some Y =>
      rw [charge,charge] at le
      exact frameEnter (ShiftOrder.changeSide (marked _) cy fit (order p ox oy (by omega))) _

private theorem bgOrder (no : ∀ i, ¬ Enters (unary C (tag 1)) (ys i))
    (e : Enters (frame (tag 1) xs) (frame (tag 1) ys)) :
    Enters (frame (unary B w) xs) (frame (unary B w) ys) := by
  rcases (constructorLaw ..).mp e with ⟨_,f,inj,sub⟩|⟨i,d⟩
  · exact frameEnter (MixedOrder.cancel (z:=tag 1) ⟨f,fun {_ _} => inj _ _,sub⟩) _
  have hit := into (SevenArms.rise (xs:=arms (tag 1) xs) (i:=0) (EChain.self _)) d
  cases i using Fin.cases with
  | zero =>
    have l : (unary C (tag 1)).nodes.length ≤ (tag 1).nodes.length := EChain.mono hit
    rw [T5.unarySize] at l
    omega
  | succ j => exact (no j hit).elim

theorem reflect (p : Payload w) {m r : Multi w u} (e : Enters m.code r.code) :
    Enters m.orig r.orig := by
  cases m with
  | gb xs clear x ok =>
    cases r with
    | gb => exact gbOrder p e
    | bg bad => rcases bad with h|h <;> contradiction
  | bg which xs _ _ _ =>
    cases r with
    | gb => rcases which with h|h <;> contradiction
    | bg _ _ _ _ h => exact bgOrder (fun i => (h i).2) e

#print axioms reflect
end TreeThree.Eight.Multi
