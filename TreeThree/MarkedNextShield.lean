import TreeThree.MarkedNextPair

/-! A two-arm game can absorb arbitrary green forests after the first
two-arm exclusion. Give mixed data more blue leaves than the marker's
size and retain each pure companion unchanged. -/
namespace TreeThree.MarkedNext
open TreeResearch NativeBranches FundingShapes EJ
open GlobalExchange (Outside Inside peak peakSpec Affordable)
open Small (E)
open Shift (Payload Clean)
open T5 (arms frame pair)
open MixedOrder (Fits frameEnter frameMatch main)

variable {p Y T U : Small.Bi} {w z X A D : Bi} {t n m : Nat}
  {xs : Fin n → Bi} {ys : Fin m → Bi}

open NineMix (blueMatch blueEnter)
variable {F V W Z : Bi}

def shield (k : Nat) (A : Bi) := DiagonalNext.frame (leaf B) k A
def box (A : Bi) (xs : Fin n → Bi) := frame (shield 1 A) xs
def count (A : Bi) := A.nodes.length + 1

theorem shieldSize (k : Nat) (A : Bi) :
    (shield k A).nodes.length = A.nodes.length + k + 1 := by
  rw [shield,DiagonalNext.frameSize,show (leaf B).nodes.length = 1 from rfl,Nat.mul_one]

theorem shieldBlue {k : Nat} (pos : 0 < k) (A : Bi) : Has (shield k A) :=
  DiagonalNext.frameTag pos A

theorem shieldClean (k : Nat) (c : Clean A) : Clean (shield k A) := by
  have ok (i) : Clean (DiagonalNext.arms (leaf B) k A i) := by
    rw [DiagonalNext.arms]
    split
    · exact c
    exact Eight.cleanB
  exact ⟨T5.Good.node (fun i => (ok i).1),T5.Good.node (fun i => (ok i).2)⟩

theorem boundArm {k : Nat} (b : Has X) (j : Fin (k+1)) :
    Enters (DiagonalNext.arms (leaf B) k X j) X := by
  rw [DiagonalNext.arms]
  split
  · exact EChain.self _
  exact b

theorem unwrap (b : Has X) (e : Enters (shield n A) (shield m X)) : Enters A X := by
  rcases (constructorLaw ..).mp e with ⟨_,f,_,sub⟩|⟨j,d⟩
  · have h := sub (Fin.last n)
    rw [DiagonalNext.arms,if_pos rfl] at h
    exact into h (boundArm b _)
  exact into (DiagonalNext.insert _ _) (into d (boundArm b _))

theorem boxBlue (A : Bi) (xs : Fin n → Bi) : Has (box A xs) :=
  into (shieldBlue (by decide : 0 < 1) A) (main _)

theorem boxClean (a : Clean A) (c : ∀ i, ¬Has (xs i)) : Clean (box A xs) := by
  have ok (j) : Clean (arms (shield 1 A) xs j) := by
    cases j using Fin.cases with
    | zero => exact shieldClean _ a
    | succ j => exact Eight.Multi.greenClean (c j)
  exact ⟨T5.Good.node (fun j => (ok j).1),T5.Good.node (fun j => (ok j).2)⟩

theorem boxSize (A : Bi) (xs : Fin n → Bi) :
    (box A xs).nodes.length = 1 + (A.nodes.length + 2 +
      ((List.finRange n).map fun i => (xs i).nodes.length).sum) := by
  rw [box,frame,GoucherSize.sizeGraft]
  simp only [List.finRange,List.map_ofFn]
  simp only [List.ofFn_succ,T5.main,T5.slot,Function.comp_def,List.sum_cons,shieldSize]

theorem boxOrder (clear : ∀ i, ¬Has (ys i))
    (e : Enters (box A xs) (box A ys)) : Fits xs ys := by
  rcases (constructorLaw ..).mp e with ⟨_,f,inj,sub⟩|⟨i,d⟩
  · exact MixedOrder.cancel (z:=shield 1 A) ⟨f,fun {_ _} => inj _ _,sub⟩
  cases i using Fin.cases with
  | zero => exact (Twin.larger _ _ d).elim
  | succ j => exact (clear j (into (boxBlue _ _) d)).elim

theorem noBox {k : Nat} (wide : 2 ≤ k)
    (big : A.nodes.length + 2 < (shield k X).nodes.length)
    (clear : ∀ j, ¬Has (ys j)) : ¬ Enters (shield k X) (box A ys) := by
  intro e
  rcases (constructorLaw ..).mp e with ⟨_,f,inj,sub⟩|⟨i,d⟩
  · have atZero (j) (h : Has (arms (shield 1 A) ys j)) : j = 0 := by
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact (clear j h).elim
    have head (i : Fin k) : f i.castSucc = 0 := by
      have h := sub i.castSucc
      rw [DiagonalNext.arms,if_neg (Fin.castSucc_ne_last _)] at h
      exact atZero _ h
    have eq := inj _ _ ((head ⟨0,by omega⟩).trans (head ⟨1,by omega⟩).symm)
    have bad : 0 = 1 := congrArg Fin.val eq
    contradiction
  cases i using Fin.cases with
  | zero =>
    have le : (shield k X).nodes.length ≤ (shield 1 A).nodes.length := EChain.mono d
    rw [shieldSize 1 A] at le
    omega
  | succ j => exact clear j (into (shieldBlue (by omega : 0 < k) X) d)

theorem countBig (A : Bi) : 2 ≤ count A := by
  have := List.length_pos_of_mem A.root
  unfold count
  omega

theorem countCost (A X : Bi) : A.nodes.length+2 < (shield (count A) X).nodes.length := by
  have := List.length_pos_of_mem X.root
  rw [shieldSize,count]
  omega

#print axioms unwrap
#print axioms boxOrder
#print axioms noBox
end TreeThree.MarkedNext
