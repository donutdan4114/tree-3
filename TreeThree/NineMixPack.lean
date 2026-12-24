import TreeThree.NineForms

/-! Pure side forests receive one distinguished arm containing blue.
A root with two separate blue arms cannot occur in such a package. -/
namespace TreeThree.NineMix
open NativeBranches FundingShapes EJ
open Shift (Clean)
open T5 (frame arms pair)
open MixedOrder (frameMatch frameEnter main)

variable {A X : Bi} {n m : Nat} {xs : Fin n → Bi} {ys : Fin m → Bi}

def mark := unary C (unary C (unary B (leaf C)))
def guardTree := unary C T5.forkTop
def package (xs : Fin n → Bi) := frame mark xs

theorem markClean : Clean mark := ShiftGood.unitClean (ShiftGood.unitClean Eight.cleanBG)

theorem markBlue : Has mark :=
  into (hasRoot _) (into (SevenArms.up _) (SevenArms.up _))

theorem guardClear : ¬ Has guardTree := by
  intro e
  rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨_,d⟩
  · contradiction
  exact Shift.Payload.clear (w:=T5.forkTop) (.inr rfl) d

theorem packageClean (clear : ∀ i, ¬ Has (xs i)) : Clean (package xs) := by
  have ok (i) : Clean (arms mark xs i) := by
    cases i using Fin.cases with
    | zero => exact markClean
    | succ i => exact Eight.Multi.greenClean (clear i)
  exact ⟨T5.Good.node (fun i => (ok i).1),T5.Good.node (fun i => (ok i).2)⟩

theorem packageBlue (xs : Fin n → Bi) : Has (package xs) := into markBlue (main xs)

theorem packageOrder (_cx : ∀ i, ¬ Has (xs i)) (cy : ∀ j, ¬ Has (ys j))
    (e : Enters (package xs) (package ys)) (z : Bi) :
    Enters (frame z xs) (frame z ys) :=
  frameEnter (frameMatch (z:=mark) rfl (fun j h => cy j (into markBlue h)) e) z

private theorem twoBlue {us : Fin m → Bi} {i j : Fin m}
    (distinct : i ≠ j) (a : Has (us i)) (b : Has (us j))
    (small : ¬ Enters (graft C us) mark) (clear : ∀ k, ¬ Has (xs k)) :
    ¬ Enters (graft C us) (package xs) := by
  intro e
  rcases (constructorLaw ..).mp e with ⟨_,f,inj,sub⟩|⟨k,d⟩
  · have atZero (k) (h : Has (arms mark xs k)) : k=0 := by
      cases k using Fin.cases with
      | zero => rfl
      | succ k => exact (clear k h).elim
    exact distinct (inj _ _ ((atZero _ (into a (sub i))).trans (atZero _ (into b (sub j))).symm))
  cases k using Fin.cases with
  | zero => exact small d
  | succ k => exact clear k (into a (into (rootChild i) d))

theorem lowPackage (b : Has A) (clear : ∀ i, ¬ Has (xs i)) :
    ¬ Enters (Mixed.low A) (package xs) :=
  twoBlue (us:=DiagonalNext.arms (leaf B) 3 A) (i:=0) (j:=1) (by decide)
    (EChain.self _) (EChain.self _) (Eight.tooBig b (X:=mark) (by decide)) clear

theorem bluePackage (b : Has A) (clear : ∀ i, ¬ Has (xs i)) :
    ¬ Enters (pair (leaf B) A) (package xs) := by
  refine twoBlue (us:=arms (leaf B) (fun _ : Fin 1 => A)) (i:=0) (j:=1)
    (by decide) (EChain.self _) b ?_ clear
  intro e
  obtain ⟨_,a⟩ := forcedDive _ _ _ _ (by decide : 1 < 2) e
  obtain ⟨_,d⟩ := forcedDive _ _ _ _ (by decide : 1 < 2) a
  have le : (pair (leaf B) A).nodes.length ≤ 2 := EChain.mono d
  have pos := List.length_pos_of_mem A.root
  rw [EightFour.pairSize,show (leaf B).nodes.length=1 from rfl] at le
  omega

theorem reduce (e : Enters mark (pair (leaf B) X)) :
    Enters (unary C (unary B (leaf C))) X := by
  have hit : ∃ i, Enters (unary C (unary B (leaf C))) (arms (leaf B) (fun _ : Fin 1 => X) i) := by
    rcases (constructorLaw ..).mp e with ⟨_,f,_,sub⟩|⟨i,d⟩
    · exact ⟨f 0,sub 0⟩
    exact ⟨i,into (SevenArms.up _) d⟩
  obtain ⟨i,d⟩ := hit
  rcases EJPrelude.twoCases i with rfl|rfl
  · exact absurd (EChain.mono d) (by decide : ¬ 3 ≤ 1)
  exact d

#print axioms markClean
#print axioms markBlue
#print axioms guardClear
#print axioms packageClean
#print axioms packageBlue
#print axioms packageOrder
#print axioms lowPackage
#print axioms bluePackage
#print axioms reduce
end TreeThree.NineMix
